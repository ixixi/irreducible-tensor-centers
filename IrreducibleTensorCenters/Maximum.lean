module

public import IrreducibleTensorCenters.Upper
public import IrreducibleTensorCenters.AffineFour

/-! # The largest affine dimension -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ι → ℕ}

theorem affine_attained (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    ∃ S : Set (Arr n K), Candidate S ∧ finrank K (diffSpan K S) = affineCap n := by
  suffices ∃ S : Set (Arr n K), Candidate S ∧ affineCap n ≤ finrank K (diffSpan K S) by
    obtain ⟨S,hS,h⟩ := this
    exact ⟨S,hS,le_antisymm (affine_upper hn hS) h⟩
  unfold affineCap
  by_cases h4 : 4 ≤ Fintype.card ι ∧ max (1 + ∑ i, (n i - 1)) (4 * univ.sup n) ≤ 9
  · obtain ⟨S,hS,e⟩ := four_example K h4.1 hn
    exact ⟨S,hS,by rw [ite_eq_left h4.1,max_eq_right h4.2];exact e⟩
  obtain ⟨A,hA,h₁⟩ := tangent_example K hd hn
  obtain ⟨B,hB,h₂⟩ := product_example K hd hn
  by_cases h : 1 + ∑ i, (n i - 1) ≤ 4 * univ.sup n
  · exact ⟨B,hB,by split <;> omega⟩
  · exact ⟨A,hA,by split <;> omega⟩

theorem affine_maximum (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    IsGreatest {k : ℕ | ∃ S : Set (Arr n K), Candidate S ∧ finrank K (diffSpan K S) = k}
      (affineCap n) := by
  refine ⟨affine_attained K hd hn,?_⟩
  rintro _ ⟨S,hS,rfl⟩
  exact affine_upper hn hS

end IrreducibleTensorCenters
