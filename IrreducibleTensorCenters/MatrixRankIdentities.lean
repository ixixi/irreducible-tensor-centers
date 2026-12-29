module

public import IrreducibleTensorCenters.MatrixDet
public import IrreducibleTensorCenters.Exchange
public import IrreducibleTensorCenters.MatrixUnique

/-! # Exact ranks for disjoint sums and the crossed difference -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Submodule
open scoped Kronecker

variable {K : Type} [Field K]

theorem rank_sub_eq_of_disjoint {m n : Type} [Fintype m] [Fintype n]
    {X Y : Matrix m n K} (hc : Disjoint (mCols X) (mCols Y))
    (hr : Disjoint (mCols X.transpose) (mCols Y.transpose)) :
    (X-Y).rank = X.rank + Y.rank := by
  have col := finrank_sup_add_finrank_inf_eq (mCols X) (mCols Y)
  rw [disjoint_iff.mp hc,finrank_bot,add_zero,finrank_mCols,finrank_mCols] at col
  have row := finrank_sup_add_finrank_inf_eq (mCols X.transpose) (mCols Y.transpose)
  rw [disjoint_iff.mp hr,finrank_bot,add_zero,finrank_mCols,finrank_mCols,
    Matrix.rank_transpose,Matrix.rank_transpose] at row
  have up := finrank_mono (mCols_sub_le X Y)
  rw [finrank_mCols,col] at up
  have lo := rank_fromRows_le_sub_of_disjoint X Y hc
  rw [rank_fromRows,row] at lo
  exact le_antisymm up lo

theorem rank_flat_sub_eq_of_disjoint {ι : Type} [DecidableEq ι] [Fintype ι] {n : ι → ℕ}
    {I : Finset ι} {x y : Arr n K}
    (hc : Disjoint (mCols (flat I x)) (mCols (flat I y)))
    (hr : Disjoint (mCols (flat Iᶜ x)) (mCols (flat Iᶜ y))) :
    (flat I (x-y)).rank = (flat I x).rank + (flat I y).rank := by
  rw [flat_sub]
  rw [flat_compl,flat_compl] at hr
  exact rank_sub_eq_of_disjoint hc hr

theorem cross_rank_eq {P Q R T : Two.M K} (hp : P.det ≠ 0) (ht : T.det ≠ 0) :
    (P ⊗ₖ Q - R ⊗ₖ T).rank = (Two.syl (P⁻¹ * R) (Q * T⁻¹)).rank := by
  have hp' := isUnit_iff_ne_zero.mpr hp
  have ht' := isUnit_iff_ne_zero.mpr ht
  have forward :
      (P⁻¹ ⊗ₖ (1 : Two.M K)) * (P ⊗ₖ Q - R ⊗ₖ T) * ((1 : Two.M K) ⊗ₖ T⁻¹) =
        Two.syl (P⁻¹ * R) (Q * T⁻¹) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      P.nonsing_inv_mul hp', Matrix.one_mul T, T.mul_nonsing_inv ht']
    simp [Two.syl]
  have reverse :
      (P ⊗ₖ (1 : Two.M K)) * Two.syl (P⁻¹ * R) (Q * T⁻¹) * ((1 : Two.M K) ⊗ₖ T) =
        P ⊗ₖ Q - R ⊗ₖ T := by
    rw [Two.syl,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
    simp [P.mul_nonsing_inv_cancel_left R hp',T.nonsing_inv_mul_cancel_right Q ht']
  apply le_antisymm
  · rw [← reverse]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [← forward]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end IrreducibleTensorCenters
