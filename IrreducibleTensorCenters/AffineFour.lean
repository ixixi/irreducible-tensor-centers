module

public import IrreducibleTensorCenters.AffineBlock
public import IrreducibleTensorCenters.MatrixFour

/-! # The nine-dimensional lower bound over infinite fields -/

@[expose] public section
namespace IrreducibleTensorCenters

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ι → ℕ}

theorem four_example (K : Type) [Field K] [Infinite K] (hd : 4 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    ∃ S : Set (Arr n K), Candidate S ∧ 9 ≤ Module.finrank K (diffSpan K S) :=
  four_block K hd hn (Two.square_lower K) (Two.square_identity K)

end IrreducibleTensorCenters
