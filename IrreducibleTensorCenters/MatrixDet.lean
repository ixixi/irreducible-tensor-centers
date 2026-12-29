module

public import IrreducibleTensorCenters.MatrixTrace
public import Mathlib.Tactic.FieldSimp

/-! # The determinant relation and its polar form -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {P Q R T : Two.M K}

/-- Polar form of the two-by-two determinant. -/
def detPolar (P R : Two.M K) := (P + R).det - P.det - R.det

theorem detPolar_eq_trace (P R : Two.M K) :
    detPolar P R = (P.adjugate * R).trace := by
  simp only [detPolar, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.adjugate_fin_two]
  ring

theorem detPolar_inv_trace (hp : P.det ≠ 0) (R : Two.M K) :
    detPolar P R = P.det * (P⁻¹ * R).trace := by
  rw [detPolar_eq_trace,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,trace_smul,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem detPolar_adjugate (P R : Two.M K) :
    detPolar P.adjugate R.adjugate = detPolar P R := by
  simp [detPolar,Matrix.det_fin_two, Matrix.adjugate_fin_two]
  ring

theorem detPolar_transpose (P R : Two.M K) :
    detPolar P.transpose R.transpose = detPolar P R := by
  rw [detPolar,← transpose_add,det_transpose,det_transpose,det_transpose]
  rfl

theorem cross_rank_iff (hp : P.det ≠ 0) (ht : T.det ≠ 0) :
    (P ⊗ₖ Q - R ⊗ₖ T).rank ≤ 2 ↔ (Two.syl (P⁻¹ * R) (Q * T⁻¹)).rank ≤ 2 := by
  have hp' := isUnit_iff_ne_zero.mpr hp
  have ht' := isUnit_iff_ne_zero.mpr ht
  constructor
  · intro h
    have he :
        (P⁻¹ ⊗ₖ (1 : Two.M K)) * (P ⊗ₖ Q - R ⊗ₖ T) * ((1 : Two.M K) ⊗ₖ T⁻¹) =
          Two.syl (P⁻¹ * R) (Q * T⁻¹) := by
      rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
        P.nonsing_inv_mul hp', Matrix.one_mul T, T.mul_nonsing_inv ht']
      simp [Two.syl]
    rw [← he]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h)
  · intro h
    have he :
        (P ⊗ₖ (1 : Two.M K)) * Two.syl (P⁻¹ * R) (Q * T⁻¹) * ((1 : Two.M K) ⊗ₖ T) =
          P ⊗ₖ Q - R ⊗ₖ T := by
      rw [Two.syl,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
      simp [P.mul_nonsing_inv_cancel_left R hp',T.nonsing_inv_mul_cancel_right Q ht']
    rw [← he]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans h)

theorem det_product_iff (hp : P.det ≠ 0) (ht : T.det ≠ 0) :
    P.det * Q.det = R.det * T.det ↔ (P⁻¹ * R).det = (Q * T⁻¹).det := by
  rw [det_mul,det_mul,det_nonsing_inv,det_nonsing_inv,Ring.inverse_eq_inv,Ring.inverse_eq_inv]
  field_simp
  exact eq_comm

theorem polar_trace_iff (hp : P.det ≠ 0) (hq : Q.det ≠ 0) :
    detPolar P R = P.det * Q.det * detPolar Q⁻¹ T⁻¹ ↔
    (P⁻¹ * R).trace = (Q * T⁻¹).trace := by
  have hq' : Q⁻¹.det ≠ 0 := by rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hq
  rw [detPolar_inv_trace hp,detPolar_inv_trace hq',Q.nonsing_inv_nonsing_inv
    (isUnit_iff_ne_zero.mpr hq), det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp

/-- A crossed cut fixes the determinant product for nonproportional factors. -/
theorem det_relation (hp : P.det ≠ 0) (hq : Q.det ≠ 0) (_hr : R.det ≠ 0) (ht : T.det ≠ 0)
    (hpr : ¬ ∃ c : K, R = c • P) (hqt : ¬ ∃ c : K, T = c • Q)
    (hd : (P ⊗ₖ Q - R ⊗ₖ T).rank ≤ 2) :
    P.det * Q.det = R.det * T.det ∧ detPolar P R = P.det * Q.det * detPolar Q⁻¹ T⁻¹ := by
  rw [det_product_iff hp ht, polar_trace_iff hp hq]
  apply Two.syl_nonscalar _ _ ((cross_rank_iff hp ht).mp hd)
  · rintro ⟨c,hc⟩
    apply hpr
    refine ⟨c,?_⟩
    have he := congrArg (P * ·) hc
    rw [P.mul_nonsing_inv_cancel_left R (isUnit_iff_ne_zero.mpr hp),Matrix.mul_smul,
      Matrix.mul_one] at he
    exact he
  · rintro ⟨c,hc⟩
    have he := congrArg (· * T) hc
    rw [T.nonsing_inv_mul_cancel_right Q (isUnit_iff_ne_zero.mpr ht),Matrix.smul_mul,
      Matrix.one_mul] at he
    have hn : c ≠ 0 := by
      intro h
      rw [he,h,zero_smul,det_zero] at hq
      exact hq rfl
    exact hqt ⟨c⁻¹,by rw [he,inv_smul_smul₀ hn]⟩

/-- Once the product is constant, proportional factors cause no exception. -/
theorem det_product_polar (hp : P.det ≠ 0) (hq : Q.det ≠ 0) (_hr : R.det ≠ 0) (ht : T.det ≠ 0)
    (hprod : P.det * Q.det = R.det * T.det) (hd : (P ⊗ₖ Q - R ⊗ₖ T).rank ≤ 2) :
    detPolar P R = P.det * Q.det * detPolar Q⁻¹ T⁻¹ := by
  rw [polar_trace_iff hp hq]
  apply Two.syl_trace ((det_product_iff hp ht).mp hprod) _ ((cross_rank_iff hp ht).mp hd)
  rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  exact mul_ne_zero hq (inv_ne_zero ht)

theorem det_relation_reverse (hp : P.det ≠ 0) (hq : Q.det ≠ 0) (ht : T.det ≠ 0)
    (hprod : P.det * Q.det = R.det * T.det)
    (hpolar : detPolar P R = P.det * Q.det * detPolar Q⁻¹ T⁻¹) :
    (P ⊗ₖ Q - R ⊗ₖ T).rank ≤ 2 := by
  rw [cross_rank_iff hp ht]
  exact Two.syl_of_eq ((det_product_iff hp ht).mp hprod) ((polar_trace_iff hp hq).mp hpolar)

theorem det_scale_inv (hp : P.det ≠ 0) :
    P.det * ((P.det)⁻¹ • P).det = 1 := by
  rw [det_smul, Fintype.card_fin]
  field_simp

theorem inv_scale_eq_adj (hp : P.det ≠ 0) :
    ((P.det)⁻¹ • P)⁻¹ = P.adjugate := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,mul_adjugate,inv_smul_smul₀ hp]

theorem det_example (hp : P.det ≠ 0) (hr : R.det ≠ 0) :
    (P ⊗ₖ ((P.det)⁻¹ • P) - R ⊗ₖ ((R.det)⁻¹ • R)).rank ≤ 2 := by
  have hq := right_ne_zero_of_mul (show P.det * ((P.det)⁻¹ • P).det ≠ 0 by
    rw [det_scale_inv hp]; exact one_ne_zero)
  have ht := right_ne_zero_of_mul (show R.det * ((R.det)⁻¹ • R).det ≠ 0 by
    rw [det_scale_inv hr]; exact one_ne_zero)
  apply det_relation_reverse hp hq ht ((det_scale_inv hp).trans (det_scale_inv hr).symm)
  rw [det_scale_inv hp,one_mul,inv_scale_eq_adj hp,inv_scale_eq_adj hr,detPolar_adjugate]

theorem det_example_transpose (hp : P.det ≠ 0) (hr : R.det ≠ 0) :
    (P ⊗ₖ ((P.det)⁻¹ • P.transpose) - R ⊗ₖ ((R.det)⁻¹ • R.transpose)).rank ≤ 2 := by
  have hp' : P.transpose.det ≠ 0 := by rwa [det_transpose]
  have hr' : R.transpose.det ≠ 0 := by rwa [det_transpose]
  have h1 := det_scale_inv hp'
  have h2 := det_scale_inv hr'
  rw [det_transpose] at h1 h2
  have hq := right_ne_zero_of_mul (h1.trans_ne one_ne_zero)
  have ht := right_ne_zero_of_mul (h2.trans_ne one_ne_zero)
  apply det_relation_reverse hp hq ht (h1.trans h2.symm)
  have hP := inv_scale_eq_adj hp'
  have hR := inv_scale_eq_adj hr'
  rw [det_transpose] at hP hR
  rw [h1,one_mul,hP,hR,detPolar_adjugate,detPolar_transpose]

end IrreducibleTensorCenters
end
end
