module

public import IrreducibleTensorCenters.AffineProduct
public import IrreducibleTensorCenters.Support

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Finset

variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι] [Field K]

namespace ProductCone

theorem detects [∀ i, NeZero (n i)] (i j k : ι) (v : Fin (n j)) (w : Fin (n k))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hv : v ≠ 0) (hw : w ≠ 0) (h : 3 ≤ n i) :
    Detects (family i j k v w K) {i} := by
  classical
  let a (t : Fin 3) : Fin (n i) := Fin.castLE h t
  let b (t : Fin 3) := if t = 1 then v else 0
  let c (t : Fin 3) := if t = 2 then w else 0
  have ha : Function.Injective a := Fin.castLE_injective h
  have hbc : Function.Injective (fun t => (b t, c t)) := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all only [b,c,Fin.reduceFinMk,Fin.isValue,
      Fin.zero_eta, Fin.reduceEq, ite_true, ite_false, Prod.mk.injEq, Ne.symm hv, Ne.symm hw]
  let r (t : Fin 3) : Word n := Pi.single i (a t)
  let s (t : Fin 3) : Word n := Function.update (Pi.single j (b t)) k (c t)
  let z (t : Fin 3) : Arr n K := point i j k v w
    (Pi.single (a t) 1, Pi.single (b t, c t) 1)
  have hvd (x y) : Box.valid (allowed i j k v w) (splice {i} (r x) (s y)) := by
    intro l
    by_cases hi : l = i
    · subst l
      simp [allowed,ij,ik]
    by_cases hj : l = j
    · subst l
      simp [allowed,splice,s,ij.symm,jk,b]
      split <;> rename_i h <;> simp [h]
    by_cases hk : l = k
    · subst l
      simp [allowed,splice,s,ik.symm,jk.symm,c]
      split <;> rename_i h <;> simp [h]
    simp [allowed,splice,s,hi,hj,hk]
  have he : ((flat {i} (∑ t, z t)).submatrix r s) = 1 := by
    ext x y
    rw [submatrix_apply, flat_apply, Finset.sum_apply, one_apply]
    simp only [z,point,hvd,ite_true]
    have h1 : splice {i} (r x) (s y) i = a x := by simp [r,splice]
    have h2 : splice {i} (r x) (s y) j = b y := by simp [s,splice,ij.symm,jk]
    have h3 : splice {i} (r x) (s y) k = c y := by simp [s,splice,ik.symm]
    simp only [h1,h2,h3,Pi.single_apply,ha.eq_iff,
      show ∀ t, ((b y,c y) = (b t,c t)) ↔ y = t from fun _ => hbc.eq_iff]
    simp
  have h₀ : (0 : Arr n K) ∈ family i j k v w K := by
    refine ⟨(0,0),⟨Set.mem_univ _,Set.mem_univ _⟩,?_⟩
    funext x; simp [point]
  refine ⟨∑ t, z t, Submodule.sum_mem _ ?_, ?_⟩
  · intro t _
    simpa only [sub_zero] using sub_mem_diffSpan K
      (show z t ∈ family i j k v w K from ⟨_,⟨Set.mem_univ _,Set.mem_univ _⟩,rfl⟩) h₀
  · have h' := rank_submatrix_le (flat {i} (∑ t, z t)) r s
    rwa [he,rank_one,Fintype.card_fin] at h'

end ProductCone

theorem product_example_high (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) (hN : 3 ≤ univ.sup n) :
    ∃ S : Set (Arr n K), Candidate S ∧ HighRank S ∧ 4 * univ.sup n ≤ finrank K (diffSpan K S) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty n
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (univ.erase i).card from by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have ij := Ne.symm (mem_erase.mp hj).1
  have ik := Ne.symm (mem_erase.mp hk).1
  obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n j))
    (by rw [Fintype.card_fin]; exact hn j) 0
  obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n k))
    (by rw [Fintype.card_fin]; exact hn k) 0
  rw [eq] at hN ⊢
  exact ⟨ProductCone.family i j k v w K, ⟨ProductCone.irred _ _ _ _ _, ProductCone.cond _ _ _ _ _,
    ProductCone.no_center _ _ _ _ _ jk hv hw⟩,
    ⟨_,ProductCone.detects _ _ _ _ _ ij ik jk hv hw hN⟩, ProductCone.lower _ _ _ _ _ ij ik jk hv hw⟩

end IrreducibleTensorCenters
