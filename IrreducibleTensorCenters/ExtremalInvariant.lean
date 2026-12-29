module

public import IrreducibleTensorCenters.ExtremalTies

/-! # Invariance of the low-rank obstruction under changes on the axes -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Finset Matrix Tangent
variable {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {n : ι → ℕ} {m : κ → ℕ}

def splitIndices (c : Word n) (I : Finset ι) :
    Word n ≃ {x // Inside c I x} × {y // Inside c Iᶜ y} where
  toFun z := (⟨part c I z,part_inside I c z⟩,⟨part c Iᶜ z,part_inside Iᶜ c z⟩)
  invFun p := splice I p.1.val p.2.val
  left_inv z := by
    funext i
    by_cases h : i ∈ I <;> simp [splice,part,h]
  right_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · by_cases h : i ∈ I
      · simp [splice,part,h]
      simp [splice,part,h,hx i h]
    · by_cases h : i ∈ I
      · simp [splice,part,h,hy i (by simp [h])]
      simp [splice,part,h]

variable (σ : κ ≃ ι) (A : (j : κ) → Matrix (Fin (m j)) (Fin (n (σ j))) K)

omit [DecidableEq κ] in
def axisMap : Arr n K →ₗ[K] Arr m K where
  toFun w x := ∑ z, (∏ j, A j (x j) (z (σ j))) * w z
  map_add' u v := by
    funext x
    simp [mul_add,sum_add_distrib]
  map_smul' t w := by
    funext x
    simp [Finset.mul_sum,mul_left_comm]

theorem rank_axisMap (c : Word n) (w : Arr n K) (J : Finset κ) :
    (flat J (axisMap σ A w)).rank ≤ (flat (J.image σ) w).rank := by
  classical
  let I := J.image σ
  let U := {x // Inside c I x}
  let V := {y // Inside c Iᶜ y}
  let : Fintype U := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  let L : Matrix (Word m) U K := of fun x u => ∏ j ∈ J, A j (x j) (u.val (σ j))
  let R : Matrix V (Word m) K := of fun v y => ∏ j ∈ Jᶜ, A j (y j) (v.val (σ j))
  let C : Matrix U V K := (flat I w).submatrix Subtype.val Subtype.val
  have eq : flat J (axisMap σ A w) = L * C * R := by
    ext x y
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply,Finset.sum_mul]
    rw [← Fintype.sum_prod_type_right',← Equiv.sum_comp (splitIndices c I)]
    apply sum_congr rfl
    intro z _
    have ea : ∏ j ∈ J, A j (splice J x y j) (z (σ j)) = L x (splitIndices c I z).1 := by
      apply prod_congr rfl
      intro j hj
      have hj' : σ j ∈ I := mem_image_of_mem _ hj
      simp [splitIndices,part,splice,hj,hj']
    have eb : ∏ j ∈ Jᶜ, A j (splice J x y j) (z (σ j)) = R (splitIndices c I z).2 y := by
      apply prod_congr rfl
      intro j hj
      have hn : j ∉ J := mem_compl.mp hj
      have hj' : σ j ∉ I := by simp [I,hn]
      simp [splitIndices,part,splice,hn,hj']
    have ec : C (splitIndices c I z).1 (splitIndices c I z).2 = w z :=
      congrArg w ((splitIndices c I).left_inv z)
    rw [← prod_mul_prod_compl J,ea,eb,ec]
    ac_rfl
  rw [eq]
  exact (rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))

theorem LowRank.axis_image {S : Set (Arr n K)} (h : LowRank (diffSpan K S))
    (hn : ∀ i, 2 ≤ n i) (D : Arr m K) :
    LowRank (diffSpan K ((fun w => axisMap σ A w - D) '' S)) := by
  have e : ((fun w => axisMap σ A w - D) '' S) =
      ((fun x => x - D) '' (axisMap σ A '' S)) := by rw [Set.image_image]
  rw [e,diffSpan_translate,diffSpan_image]
  rintro _ ⟨w,hw,rfl⟩ J
  let c : Word n := fun i => ⟨0,by have := hn i;omega⟩
  exact (rank_axisMap σ A c w J).trans (h w hw _)

theorem low_high_inequivalent {S : Set (Arr n K)} {T : Set (Arr m K)}
    (hn : ∀ i, 2 ≤ n i) (hl : LowRank (diffSpan K S)) (hh : HighRank T)
    (D : Arr m K) : (fun w => axisMap σ A w - D) '' S ≠ T := by
  rintro rfl
  exact highRank_iff.mp hh (hl.axis_image σ A hn D)

end IrreducibleTensorCenters
