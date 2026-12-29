module

public import IrreducibleTensorCenters.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Column spaces, disjointness and compression spaces -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {K m n p : Type} [Field K]

/-- Column space of a single matrix, distinct from the support of all differences. -/
def mCols (X : Matrix m n K) : Submodule K (m → K) :=
  span K (Set.range X.col)

theorem col_mem_mCols (X : Matrix m n K) (j : n) : X.col j ∈ mCols X :=
  subset_span ⟨j, rfl⟩

theorem mCols_le {X : Matrix m n K} {U : Submodule K (m → K)} :
    mCols X ≤ U ↔ ∀ j, X.col j ∈ U := by
  refine ⟨fun h j => h (col_mem_mCols X j), fun h => span_le.mpr ?_⟩
  rintro _ ⟨j, rfl⟩
  exact h j

@[simp]
theorem mCols_fromCols (X : Matrix m n K) (Y : Matrix m p K) :
    mCols (X.fromCols Y) = mCols X ⊔ mCols Y := by
  apply le_antisymm
  · rw [mCols_le]
    rintro (i|j)
    · exact (le_sup_left : mCols X ≤ mCols X ⊔ mCols Y) (col_mem_mCols X i)
    · exact (le_sup_right : mCols Y ≤ mCols X ⊔ mCols Y) (col_mem_mCols Y j)
  · exact sup_le (mCols_le.mpr fun j => col_mem_mCols (X.fromCols Y) (.inl j))
      (mCols_le.mpr fun j => col_mem_mCols (X.fromCols Y) (.inr j))

/-- Matrices whose columns lie in the specified left support. -/
def colBlock (U : Submodule K (m → K)) : Submodule K (Matrix m n K) where
  carrier := {X | ∀ j, X.col j ∈ U}
  zero_mem' _ := U.zero_mem
  add_mem' hx hy j := U.add_mem (hx j) (hy j)
  smul_mem' a _ hx j := U.smul_mem a (hx j)

theorem mem_colBlock {U : Submodule K (m → K)} {X : Matrix m n K} :
    X ∈ colBlock U ↔ mCols X ≤ U := mCols_le.symm

/-- Matrices whose rows lie in the specified right support. -/
def rowBlock (V : Submodule K (n → K)) : Submodule K (Matrix m n K) where
  carrier := {X | ∀ i, X.row i ∈ V}
  zero_mem' _ := V.zero_mem
  add_mem' hx hy i := V.add_mem (hx i) (hy i)
  smul_mem' a _ hx i := V.smul_mem a (hx i)

theorem mem_rowBlock {V : Submodule K (n → K)} {X : Matrix m n K} :
    X ∈ rowBlock V ↔ mCols X.transpose ≤ V := mCols_le.symm

theorem diffSpan_le_of_shift {S : Set (Matrix m n K)} {D : Matrix m n K}
    {U : Submodule K (Matrix m n K)} (h : ∀ X ∈ S, X - D ∈ U) : diffSpan K S ≤ U := by
  apply span_le.mpr
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  rw [← sub_sub_sub_cancel_right X Y D]
  exact U.sub_mem (h X hX) (h Y hY)

theorem matrixLeft_le {S : Set (Matrix m n K)} {U : Submodule K (m → K)}
    (h : diffSpan K S ≤ colBlock U) : matrixLeft S ≤ U := by
  apply span_le.mpr
  rintro _ ⟨Z,hZ,j,rfl⟩
  exact h hZ j

theorem matrixRight_le {S : Set (Matrix m n K)} {V : Submodule K (n → K)}
    (h : diffSpan K S ≤ rowBlock V) : matrixRight S ≤ V := by
  apply span_le.mpr
  rintro _ ⟨Z,hZ,i,rfl⟩
  exact h hZ i

variable [Fintype n]

theorem finrank_mCols (X : Matrix m n K) : finrank K (mCols X) = X.rank :=
  X.rank_eq_finrank_span_cols.symm

theorem rank_le_of_colBlock {U : Submodule K (m → K)} [Fintype m]
    {X : Matrix m n K} (h : X ∈ colBlock U) : X.rank ≤ finrank K U := by
  rw [← finrank_mCols]
  exact finrank_mono (mem_colBlock.mp h)

theorem rank_le_of_rowBlock {V : Submodule K (n → K)} [Fintype m]
    {X : Matrix m n K} (h : X ∈ rowBlock V) : X.rank ≤ finrank K V := by
  rw [← X.rank_transpose]
  exact rank_le_of_colBlock (mem_colBlock.mpr (mem_rowBlock.mp h))

theorem rank_le_of_compression [Fintype m] {U : Submodule K (m → K)}
    {V : Submodule K (n → K)} {X : Matrix m n K} (h : X ∈ colBlock U ⊔ rowBlock V) :
    X.rank ≤ finrank K U + finrank K V := by
  obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp h
  have hu := rank_le_of_colBlock hy
  have hv := rank_le_of_rowBlock hz
  have hl : mCols (Y + Z) ≤ mCols Y ⊔ mCols Z := by
    rw [mCols_le]
    exact fun j => Submodule.mem_sup.mpr
      ⟨Y.col j,col_mem_mCols Y j,Z.col j,col_mem_mCols Z j,rfl⟩
  have hs := finrank_sup_add_finrank_inf_eq (mCols Y) (mCols Z)
  have hm := finrank_mono hl
  rw [finrank_mCols,finrank_mCols] at hs
  rw [finrank_mCols] at hm
  omega


/-- If the columns are disjoint, the difference sees all rows of both matrices. -/
theorem rank_fromRows_le_sub_of_disjoint (X Y : Matrix m n K)
    (h : Disjoint (mCols X) (mCols Y)) :
    (X.fromRows Y).rank ≤ (X - Y).rank := by
  have hker : (X - Y).mulVecLin.ker ≤ (X.fromRows Y).mulVecLin.ker := by
    intro z hz
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero] at hz
    rw [LinearMap.mem_ker,mulVecLin_apply,fromRows_mulVec]
    have hz' : X *ᵥ z = 0 := by
      apply Submodule.disjoint_def.mp h
      · rw [mCols, ← range_mulVecLin]
        exact ⟨z,rfl⟩
      · rw [hz,mCols,← range_mulVecLin]
        exact ⟨z,rfl⟩
    rw [← hz,hz']
    funext i
    cases i <;> rfl
  have hd := finrank_mono hker
  have h1 := (X - Y).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (X.fromRows Y).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

theorem rank_fromRows [Fintype m] (X Y : Matrix m n K) :
    (X.fromRows Y).rank = finrank K ↥(mCols X.transpose ⊔ mCols Y.transpose) := by
  rw [← rank_transpose,transpose_fromRows,← finrank_mCols,mCols_fromCols]

theorem rank_fromCols (X Y : Matrix m n K) :
    (X.fromCols Y).rank = finrank K ↥(mCols X ⊔ mCols Y) := by
  rw [← finrank_mCols,mCols_fromCols]

end IrreducibleTensorCenters
end
end
