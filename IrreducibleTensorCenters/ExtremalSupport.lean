module

public import IrreducibleTensorCenters.ExtremalFrame

/-! # Recovering the supports from an arbitrary three-axis placement -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset Two Function
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {D : Arr n K}

omit [Fintype ι] in
theorem leg_bound_of_slices (t : ι) {r : ℕ}
    (U : Matrix (Fin (n t)) (Fin r) K)
    (h : ∀ x ∈ S, ∀ b : Word n, ∃ a : Fin r → K,
      ∀ y : Word n, (x-D) (splice {t} y b) = ∑ l, U (y t) l * a l) :
    legDim S t ≤ r := by
  let L : (Fin r → K) →ₗ[K] Arr n K :=
    { toFun := fun a y => ∑ l, U (y t) l * a l
      map_add' := by intros;ext;simp [mul_add,sum_add_distrib]
      map_smul' := by intros;ext;simp [mul_left_comm,mul_sum] }
  have he (x) (hx : x ∈ S) (b) : slice {t} b (x-D) ∈ L.range := by
    obtain ⟨a,ha⟩ := h x hx b
    exact ⟨a,funext fun y => (ha y).symm⟩
  have le : cutSupport S {t} ≤ L.range := by
    rw [cutSupport_le]
    intro z hz b
    suffices diffSpan K S ≤ L.range.comap (slice {t} b) from this hz
    apply span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change slice {t} b (x-y) ∈ L.range
    rw [← sub_sub_sub_cancel_right x y D,map_sub]
    exact sub_mem (he x hx b) (he y hy b)
  exact (finrank_mono le).trans (L.finrank_range_le.trans (by simp))

namespace ProductFrame
variable (C : ProductFrame n K)

theorem fixed_splice (a b : Word n) {t : ι} (h : t ∈ ({C.i,C.j,C.k} : Finset ι)) :
    C.fixed (splice {t} a b) = C.fixed b := by
  apply prod_congr rfl
  intro l hl
  have ne : l ≠ t := fun e => (mem_compl.mp hl) (e.symm ▸ h)
  simp [splice,ne]

theorem split (hs : C.contains S D) : TensorCutCenter S {C.i} D := by
  intro x hx
  obtain ⟨u,P,e⟩ := hs x hx
  rw [e,rank_one_iff_exchange]
  intro a b
  simp only [point,C.fixed_splice _ _ (show C.i ∈ ({C.i,C.j,C.k} : Finset ι) by simp)]
  simp [splice,C.ij.symm,C.ik.symm]
  ring

theorem leg_j (hs : C.contains S D) : legDim S C.j ≤ 2 := by
  refine leg_bound_of_slices (D:=D) _ C.A ?_
  intro x hx b
  obtain ⟨u,P,e⟩ := hs x hx
  refine ⟨fun l => u (b C.i) * C.fixed b * (P * C.B.transpose) l (b C.k),fun y => ?_⟩
  rw [e,point,C.fixed_splice _ _ (by simp),Matrix.mul_assoc,Matrix.mul_apply]
  simp only [splice,mem_singleton,C.ij,C.jk.symm,ite_true,ite_false,mul_sum]
  apply sum_congr rfl
  intro l _
  ring

theorem leg_k (hs : C.contains S D) : legDim S C.k ≤ 2 := by
  refine leg_bound_of_slices (D:=D) _ C.B ?_
  intro x hx b
  obtain ⟨u,P,e⟩ := hs x hx
  refine ⟨fun l => u (b C.i) * C.fixed b * (C.A * P) (b C.j) l,fun y => ?_⟩
  rw [e,point,C.fixed_splice _ _ (by simp),Matrix.mul_apply]
  simp only [splice,mem_singleton,C.ik,C.jk,ite_true,ite_false,mul_sum,transpose_apply]
  apply sum_congr rfl
  intro l _
  ring

theorem leg_fixed (hs : C.contains S D) (t : ι) (ht : t ∉ ({C.i,C.j,C.k} : Finset ι)) :
    legDim S t ≤ 1 := by
  refine leg_bound_of_slices (D:=D) t (Matrix.of fun a (_ : Fin 1) => C.v t a) ?_
  intro x hx b
  obtain ⟨u,P,e⟩ := hs x hx
  let T := ({C.i,C.j,C.k} : Finset ι)ᶜ
  refine ⟨fun _ => u (b C.i) * (∏ r ∈ T.erase t, C.v r (b r)) *
    (C.A * P * C.B.transpose) (b C.j) (b C.k),fun y => ?_⟩
  have f : C.fixed (splice {t} y b) = C.v t (y t) * ∏ r ∈ T.erase t, C.v r (b r) := by
    unfold fixed
    rw [← mul_prod_erase _ _ (show t ∈ T from mem_compl.mpr ht)]
    congr 1
    · simp [splice]
    apply prod_congr rfl
    intro l hl
    simp [splice,(mem_erase.mp hl).1]
  simp only [mem_insert,mem_singleton,not_or] at ht
  rw [e,point,f]
  simp [splice,Ne.symm ht.1,Ne.symm ht.2.1,Ne.symm ht.2.2]
  ring

theorem shape (hs : C.contains S D) (hh : finrank K (diffSpan K S) = 4 * univ.sup n) :
    ProductShape S C.i := by
  have ai : legDim S C.i ≤ univ.sup n := (legDim_le S _).trans_eq C.full
  have aj := C.leg_j hs
  have ak := C.leg_k hs
  have b : 4 * univ.sup n ≤ legDim S C.i * (legDim S C.j * legDim S C.k) := by
    have h := cutSupport_prod_le S univ
    rw [cutSupport_univ,hh,← prod_mul_prod_compl {C.i,C.j,C.k},
      prod_insert (by simp [C.ij,C.ik]),prod_insert (by simp [C.jk]),prod_singleton] at h
    have l : ∏ t ∈ ({C.i,C.j,C.k} : Finset ι)ᶜ, legDim S t ≤ 1 :=
      (prod_le_prod (g:=fun _ => 1) (fun t ht => C.leg_fixed hs t (mem_compl.mp ht))).trans
        (by simp)
    exact h.trans ((Nat.mul_le_mul_left _ l).trans_eq (mul_one _))
  have big := C.big
  have eq : legDim S C.i = univ.sup n := by
    have hh := b.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul aj ak))
    omega
  have ej : legDim S C.j = 2 := by
    by_contra! ne
    have hh := b.trans (Nat.mul_le_mul ai (Nat.mul_le_mul (show legDim S C.j ≤ 1 by omega) ak))
    omega
  have ek : legDim S C.k = 2 := by
    by_contra! ne
    have hh := b.trans (Nat.mul_le_mul ai (Nat.mul_le_mul aj (show legDim S C.k ≤ 1 by omega)))
    omega
  refine ⟨big,eq,C.j,C.k,C.jk,?_,ej,ek⟩
  ext t
  by_cases hj : t = C.j
  · subst t;simp [active,ej,C.ij.symm]
  by_cases hk : t = C.k
  · subst t;simp [active,ek,C.ik.symm]
  by_cases hi : t = C.i
  · simp [hi,C.ij,C.ik]
  have m := C.leg_fixed hs t (by simp [hi,hj,hk])
  simp [hj,hk,active,show ¬ 2 ≤ legDim S t by omega]

end ProductFrame
end IrreducibleTensorCenters
