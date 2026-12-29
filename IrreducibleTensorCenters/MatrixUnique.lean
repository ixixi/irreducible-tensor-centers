module

public import IrreducibleTensorCenters.MatrixTools

/-! # Uniqueness from one high-rank direction -/

@[expose] public section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {K m n : Type} [Field K]

theorem mCols_sub_le (X Y : Matrix m n K) : mCols (X - Y) ≤ mCols X ⊔ mCols Y := by
  rw [mCols_le]
  intro j
  exact Submodule.sub_mem _
    ((le_sup_left : mCols X ≤ mCols X ⊔ mCols Y) (col_mem_mCols X j))
    ((le_sup_right : mCols Y ≤ mCols X ⊔ mCols Y) (col_mem_mCols Y j))

variable [Fintype m] [Fintype n]

theorem rank_pos_of_ne_zero {A : Matrix m n K} (ha : A ≠ 0) : 1 ≤ A.rank := by
  rw [← finrank_mCols,one_le_finrank_iff]
  intro h
  apply ha
  ext i j
  have hz := col_mem_mCols A j
  rw [h, Submodule.mem_bot] at hz
  exact congrFun hz i

/-- Two radius-one conditions at distance one force a common row or column direction. -/
theorem parallel_of_rank_one {X A : Matrix m n K} (ha : A.rank = 1) (hx : X.rank ≤ 1)
    (hd : (X - A).rank ≤ 1) :
    mCols X ≤ mCols A ∨ mCols X.transpose ≤ mCols A.transpose := by
  by_cases h : Disjoint (mCols X) (mCols A)
  · right
    have hr := (rank_fromRows_le_sub_of_disjoint X A h).trans hd
    rw [rank_fromRows] at hr
    have eq : mCols A.transpose = mCols X.transpose ⊔ mCols A.transpose :=
      eq_of_le_of_finrank_le le_sup_right (by rw [finrank_mCols,rank_transpose,ha]; exact hr)
    exact le_sup_left.trans eq.ge
  · left
    have hh : 1 ≤ finrank K ↥(mCols X ⊓ mCols A) :=
      one_le_finrank_iff.mpr (fun e => h (disjoint_iff.mpr e))
    have eq : mCols X ⊓ mCols A = mCols X :=
      eq_of_le_of_finrank_le inf_le_left (by rw [finrank_mCols]; exact hx.trans hh)
    exact eq.ge.trans inf_le_right

/-- At distance at least two the two column spaces together exhaust the difference. -/
theorem inside_of_rank_two {X A : Matrix m n K} (ha : 2 ≤ A.rank) (hx : X.rank ≤ 1)
    (hd : (X - A).rank ≤ 1) :
    mCols X ≤ mCols A ∧ A.rank ≤ 2 := by
  have hl : mCols A ≤ mCols X ⊔ mCols (X - A) := by
    simpa only [sub_sub_cancel] using mCols_sub_le X (X - A)
  have hu := finrank_sup_add_finrank_inf_eq (mCols X) (mCols (X - A))
  rw [finrank_mCols,finrank_mCols] at hu
  have he : mCols A = mCols X ⊔ mCols (X - A) :=
    eq_of_le_of_finrank_le hl (by rw [finrank_mCols]; omega)
  refine ⟨le_sup_left.trans he.ge, ?_⟩
  rw [← finrank_mCols,he]
  omega

/-- A single direction of rank at least three forces uniqueness over any field.
No irreducibility or pairwise rank bound is used. -/
theorem matrixCenter_unique {S : Set (Matrix m n K)} {D E : Matrix m n K}
    (h : ∃ Z ∈ diffSpan K S, 3 ≤ Z.rank)
    (hD : ∀ X ∈ S, (X - D).rank ≤ 1) (hE : ∀ X ∈ S, (X - E).rank ≤ 1) : D = E := by
  obtain ⟨Z,hZ,hz⟩ := h
  by_contra hn
  let A := E - D
  have ha : 1 ≤ A.rank := rank_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))
  have hd (X) (hX : X ∈ S) : (X - D - A).rank ≤ 1 := by
    rw [show A = E - D from rfl, sub_sub_sub_cancel_right]
    exact hE X hX
  rcases ha.eq_or_lt with he|he
  · have hle : diffSpan K S ≤ colBlock (mCols A) ⊔ rowBlock (mCols A.transpose) := by
      apply diffSpan_le_of_shift (D := D)
      intro X hX
      rcases parallel_of_rank_one he.symm (hD X hX) (hd X hX) with hl|hr
      · exact Submodule.mem_sup_left (mem_colBlock.mpr hl)
      · exact Submodule.mem_sup_right (mem_rowBlock.mpr hr)
    have hh := rank_le_of_compression (hle hZ)
    rw [finrank_mCols,finrank_mCols,rank_transpose] at hh
    omega
  · have hle : diffSpan K S ≤ colBlock (mCols A) :=
      diffSpan_le_of_shift (D := D) fun X hX =>
        mem_colBlock.mpr (inside_of_rank_two he (hD X hX) (hd X hX)).1
    have hh := rank_le_of_colBlock (hle hZ)
    rw [finrank_mCols] at hh
    have hne : S.Nonempty := by
      by_contra hab
      have ht : diffSpan K S ≤ (⊥ : Submodule K (Matrix m n K)) :=
        diffSpan_le_of_shift (D := D) fun X hX => (hab ⟨X,hX⟩).elim
      have hz0 : Z = 0 := ht hZ
      rw [hz0,rank_zero] at hz
      omega
    obtain ⟨X,hX⟩ := hne
    have h2 := (inside_of_rank_two he (hD X hX) (hd X hX)).2
    omega

end IrreducibleTensorCenters
end
