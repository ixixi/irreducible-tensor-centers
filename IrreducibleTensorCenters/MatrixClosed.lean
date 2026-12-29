module

public import IrreducibleTensorCenters.Basic
public import IrreducibleTensorCenters.MatrixMinors

/-! # Closed rank conditions on polynomial matrix families -/

@[expose] public section
namespace IrreducibleTensorCenters

variable {K m n p q A σ : Type} [Field K] {coord : A → σ → K} {S : Set A}

/-- Polynomial dependence in every entry. -/
def PolyMat (coord : A → σ → K) (P : A → Matrix m n K) : Prop :=
  ∀ i j, PolyFn coord (fun x => P x i j)

variable {P : A → Matrix m n K} {Q : A → Matrix p q K}

theorem PolyMat.transpose (hp : PolyMat coord P) :
    PolyMat coord (fun x => (P x).transpose) := fun i j => hp j i

theorem PolyMat.minor (hp : PolyMat coord P) {k : ℕ} (i : Fin k → m) (j : Fin k → n) :
    PolyFn coord (fun x => ((P x).submatrix i j).det) := by
  simp only [Matrix.det_apply', Matrix.submatrix_apply]
  apply PolyFn.sum
  intro s _
  apply PolyFn.mul (.const _)
  apply PolyFn.prod
  intro l _
  exact hp _ _

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Simultaneous realization of two witnessed strict lower bounds. -/
theorem Irred.rank_meet (hi : Irred coord S) (hp : PolyMat coord P) (hq : PolyMat coord Q)
    {k l : ℕ} (hk : ∃ x ∈ S, k < (P x).rank) (hl : ∃ x ∈ S, l < (Q x).rank) :
    ∃ x ∈ S, k < (P x).rank ∧ l < (Q x).rank := by
  simp only [← not_le, rank_le_iff_minors, not_forall] at hk hl
  obtain ⟨x,hx,i,j,hx'⟩ := hk
  obtain ⟨y,hy,a,b,hy'⟩ := hl
  obtain ⟨z,hz,hp',hq'⟩ := hi.meet (hp.minor i j) (hq.minor a b) ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  exact ⟨z,hz, lt_of_not_ge fun h => hp' ((rank_le_iff_minors _ _).mp h i j),
    lt_of_not_ge fun h => hq' ((rank_le_iff_minors _ _).mp h a b)⟩

theorem Irred.rank_or (hi : Irred coord S) (hp : PolyMat coord P) (hq : PolyMat coord Q)
    {k l : ℕ} (h : ∀ x ∈ S, (P x).rank ≤ k ∨ (Q x).rank ≤ l) :
    (∀ x ∈ S, (P x).rank ≤ k) ∨ (∀ x ∈ S, (Q x).rank ≤ l) := by
  by_contra! h'
  obtain ⟨x,hx,hk,hl⟩ := hi.rank_meet hp hq h'.1 h'.2
  exact (h x hx).elim (not_le_of_gt hk) (not_le_of_gt hl)

end IrreducibleTensorCenters
end
