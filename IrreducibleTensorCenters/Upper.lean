module

public import IrreducibleTensorCenters.Exception
public import IrreducibleTensorCenters.Nine
public import IrreducibleTensorCenters.AffineProduct

/-! # Upper bound for the affine dimension -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Finset
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}

theorem four_exception_bound (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hn : ¬ ∃ D, IsCenter S D) (hl : DoubleSide S I) (hr : DoubleSide S Iᶜ) :
    finrank K (diffSpan K S) ≤ 9 := by
  by_cases h : ∃ D, TensorCutCenter S I D
  · obtain ⟨D,hD⟩ := h
    exact four_side_bound hi hb hd hD (fun e => hn ⟨D,e⟩) hl hr
  have he := diffSpan_dim_le S I
  rw [(no_cut_case hi hb hd h).1,(no_cut_case hi hb hd.compl (no_cut_compl h)).1] at he
  exact he

theorem high_bound (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hn : ¬ ∃ D, IsCenter S D) :
    finrank K (diffSpan K S) ≤ max (4 * univ.sup n) (if 4 ≤ Fintype.card ι then 9 else 0) := by
  have t := diffSpan_dim_le S I
  rcases exceptional hi hb hd hn with ⟨l,_,l',r'⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · have hm := l.dim
    rw [l',r'] at t
    rw [l'] at hm
    omega
  · rw [Nat.mul_comm] at t
    exact le_max_of_le_left (t.trans (Nat.mul_le_mul r.dim l.dim))
  · exact le_max_of_le_left (t.trans (Nat.mul_le_mul l.dim r.dim))
  · have he := (active S).card_le_univ
    rw [active_card S I, l.size, r.size] at he
    rw [ite_eq_left he]
    exact le_max_of_le_right (four_exception_bound hi hb hd hn l r)

/-- The upper bound works over an arbitrary field. -/
theorem affine_upper (hn : ∀ i, 2 ≤ n i) (h : Candidate S) :
    finrank K (diffSpan K S) ≤ affineCap n := by
  unfold affineCap
  by_cases hd : HighRank S
  · obtain ⟨I,hI⟩ := hd
    rw [max_assoc]
    exact le_max_of_le_right (high_bound h.1 h.2.1 hI h.2.2)
  · have low : LowRank (diffSpan K S) := by_contra fun e => hd (highRank_iff.mpr e)
    exact le_max_of_le_left (lowRank_bound hn _ low)

end IrreducibleTensorCenters
