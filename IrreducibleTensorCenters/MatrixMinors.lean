module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rank conditions in coordinates -/

@[expose] public section
namespace IrreducibleTensorCenters

open Module

variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

/-- Every number up to the rank can be realized by restricting the rows. -/
theorem pick_rows (X : Matrix m n K) {k : ℕ} (h : k ≤ X.rank) :
    ∃ i : Fin k → m, (X.submatrix i id).rank = k := by
  classical
  obtain ⟨ι, r, hr, hspan, hind⟩ := exists_linearIndependent' K X.row
  let := Fintype.ofInjective r hr
  have hk : Fintype.card (Fin k) ≤ Fintype.card ι := by
    rw [Fintype.card_fin, ← finrank_span_eq_card hind, hspan, ← X.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
  refine ⟨r ∘ e, ?_⟩
  have he : LinearIndependent K (X.submatrix (r ∘ e) id).row := hind.comp e e.injective
  exact he.rank_matrix.trans (Fintype.card_fin k)

/-- No assumptions on the dimensions are necessary, even for the empty matrix. -/
theorem rank_le_iff_minors (X : Matrix m n K) (k : ℕ) :
    X.rank ≤ k ↔ ∀ (i : Fin (k+1) → m) (j : Fin (k+1) → n), (X.submatrix i j).det = 0 := by
  constructor
  · intro hk i j
    by_contra h
    have hl := (X.rank_submatrix_le i j).trans hk
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hl
    exact Nat.not_succ_le_self k hl
  · contrapose!
    intro h
    obtain ⟨i, hi⟩ := pick_rows X (k := k+1) h
    obtain ⟨j, hj⟩ := pick_rows (X.submatrix i id).transpose (k := k+1)
      (by rw [Matrix.rank_transpose, hi])
    have full : (X.submatrix i j).rank = Fintype.card (Fin (k+1)) := by
      rw [← Matrix.rank_transpose, Fintype.card_fin]
      exact hj
    have unit := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr full)
    exact ⟨i, j, ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero⟩

end IrreducibleTensorCenters
end
