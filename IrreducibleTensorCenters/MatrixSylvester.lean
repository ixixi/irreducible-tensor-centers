module

public import IrreducibleTensorCenters.MatrixMinors
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # A two-by-two Sylvester operator via its signed minors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix
open scoped Kronecker

namespace Two

abbrev Ix := Fin 2 × Fin 2
abbrev M (K : Type) := Matrix (Fin 2) (Fin 2) K

/-- The three indices remaining after deleting one index in lexicographic order. -/
def keep : Ix → Fin 3 → Ix
  | (0,0) => ![(0,1),(1,0),(1,1)]
  | (0,1) => ![(0,0),(1,0),(1,1)]
  | (1,0) => ![(0,0),(0,1),(1,1)]
  | (1,1) => ![(0,0),(0,1),(1,0)]

theorem factors_keep (f : Fin 3 → Ix) :
    ∃ i : Ix, ∃ g : Fin 3 → Fin 3, keep i ∘ g = f := by
  have h : ¬ Function.Surjective f := by
    intro hh
    have hle := Fintype.card_le_of_surjective _ hh
    simp [Ix] at hle
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have aux : ∀ x y : Ix, y ≠ x → ∃ j, keep x j = y := by decide
  choose g hg using fun j => aux i (f j) (hi j)
  exact ⟨i,g,funext hg⟩

variable {K : Type} [Field K]

def signedMinor (X : Matrix Ix Ix K) (i j : Ix) : K :=
  (-1 : K) ^ (i.2.val + j.2.val) * (X.submatrix (keep j) (keep i)).det

/-- The sixteen signed minors suffice even though the test allows arbitrary triples. -/
theorem rank_iff_signedMinor (X : Matrix Ix Ix K) :
    X.rank ≤ 2 ↔ ∀ i j, signedMinor X i j = 0 := by
  constructor
  · intro h i j
    rw [signedMinor,(rank_le_iff_minors _ _).mp h,mul_zero]
  · intro h
    apply (rank_le_iff_minors _ _).mpr
    intro i j
    obtain ⟨a,p,rfl⟩ := factors_keep i
    obtain ⟨b,q,rfl⟩ := factors_keep j
    have hz : (X.submatrix (keep a) (keep b)).det = 0 :=
      (mul_eq_zero.mp (h b a)).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [← submatrix_submatrix]
    by_contra hn
    have hl := (X.submatrix (keep a) (keep b)).rank_submatrix_le p q
    rw [rank_of_det_ne_zero hn] at hl
    have hu := (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (le_antisymm
        (Matrix.rank_le_card_width _) hl)))
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hz

def syl (A B : M K) : Matrix Ix Ix K := (1 : M K) ⊗ₖ B - A ⊗ₖ (1 : M K)

/-- The adjugate of B² − tr(A)B + det(A)I. -/
def defect (A B : M K) : M K :=
  (A.det - B.det) • (1 : M K) + (B.trace - A.trace) • B.adjugate

set_option maxHeartbeats 950000 in
/-- A cofactor expansion in two-by-two blocks, with no division by two. -/
theorem syl_cofactor (A B : M K) (i j : Ix) :
    signedMinor (syl A B) i j =
    ((1 : M K) ⊗ₖ (B * defect A B) - A.adjugate ⊗ₖ defect A B) i j := by
  simp only [signedMinor, Matrix.det_fin_three, Matrix.submatrix_apply]
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [keep,syl,defect,Matrix.det_fin_two,
      Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;> ring

end Two
end IrreducibleTensorCenters
end
end
