module

public import IrreducibleTensorCenters.RigidGraph
import Mathlib.Tactic.LinearCombination

/-! # Two-by-two determinant similitudes in arbitrary characteristic -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.Two
open Matrix
variable {K : Type} [Field K]

theorem split_singular (A : M K) (ha : A.det = 0) :
    ∃ u v : Fin 2 → K, ∀ i j, A i j = u i * v j := by
  by_cases h : ∀ i, A i 0 = 0
  · refine ⟨fun i => A i 1,![0,1],fun i j => ?_⟩
    fin_cases j <;> simp [h]
  push Not at h
  obtain ⟨p,hp⟩ := h
  refine ⟨fun i => A i 0,fun j => A p j / A p 0,fun i j => ?_⟩
  rw [← mul_div_assoc,eq_div_iff hp]
  rw [det_fin_two] at ha
  fin_cases i <;> fin_cases j <;> fin_cases p <;>
    simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one] <;> first | linear_combination 0 * ha | linear_combination ha | linear_combination -ha

def e₀ (K : Type) [Field K] : M K := !![1,0;0,0]
def e₁ (K : Type) [Field K] : M K := !![0,0;0,1]
def e₂ (K : Type) [Field K] : M K := !![0,1;0,0]
def e₃ (K : Type) [Field K] : M K := !![0,0;1,0]

theorem normalize_pair (A B : M K) (ha : A.det = 0) (hb : B.det = 0) :
    ∃ L R : M K, L * e₀ K * R = A ∧ L * e₁ K * R = B ∧ L * R = A + B := by
  obtain ⟨u,v,hu⟩ := split_singular A ha
  obtain ⟨w,t,hw⟩ := split_singular B hb
  refine ⟨Matrix.of fun i j => ![u i,w i] j,Matrix.of fun i j => ![v j,t j] i,?_,?_,?_⟩
  all_goals ext i j; simp [mul_apply,Fin.sum_univ_two,e₀,e₁,hu,hw]

theorem normalized_entries (f : M K →ₗ[K] M K) (hd : ∀ P, (f P).det = P.det)
    (h₀ : f (e₀ K) = e₀ K) (h₁ : f (e₁ K) = e₁ K) (P : M K) :
    f P 0 0 = P 0 0 ∧ f P 1 1 = P 1 1 ∧ f P 0 1 * f P 1 0 = P 0 1 * P 1 0 := by
  have t := hd P
  have t₀ := hd (P + e₀ K)
  have t₁ := hd (P + e₁ K)
  rw [map_add,h₀] at t₀
  rw [map_add,h₁] at t₁
  simp [e₀,e₁,det_fin_two] at t t₀ t₁
  have a : f P 0 0 = P 0 0 := by linear_combination t₁ - t
  have b : f P 1 1 = P 1 1 := by linear_combination t₀ - t
  exact ⟨a,b,by rw [a,b] at t; linear_combination -t⟩

theorem normalized_shape (f : M K →ₗ[K] M K) (hd : ∀ P, (f P).det = P.det)
    (h₀ : f (e₀ K) = e₀ K) (h₁ : f (e₁ K) = e₁ K) :
    ∃ D E : M K, D.det ≠ 0 ∧ E.det ≠ 0 ∧
      ((∀ P, f P = D * P * E) ∨ ∀ P, f P = D * P.transpose * E) := by
  let U := f (e₂ K)
  let V := f (e₃ K)
  have he := normalized_entries f hd h₀ h₁
  have hu : U 0 1 * U 1 0 = 0 := by simpa [U,e₂] using (he (e₂ K)).2.2
  have rel (P) : f P 0 1 * U 1 0 + U 0 1 * f P 1 0 = P 1 0 := by
    have t := (he (P+e₂ K)).2.2
    rw [map_add,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply] at t
    change (_ + U 0 1) * (_ + U 1 0) = (_ + 1) * (_ + 0) at t
    linear_combination t - hu - (he P).2.2
  have hV : V 0 1 * V 1 0 = 0 := by simpa [V,e₃] using (he (e₃ K)).2.2
  have rel' (P) : f P 0 1 * V 1 0 + V 0 1 * f P 1 0 = P 0 1 := by
    have t := (he (P+e₃ K)).2.2
    rw [map_add,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply] at t
    change (_ + V 0 1) * (_ + V 1 0) = (_ + 0) * (_ + 1) at t
    linear_combination t - hV - (he P).2.2
  have uv : V 0 1 * U 1 0 + U 0 1 * V 1 0 = 1 := rel (e₃ K)
  rcases mul_eq_zero.mp hu with u|u
  · rw [u,zero_mul,add_zero] at uv
    have v := (mul_eq_zero.mp hV).resolve_left (left_ne_zero_of_mul (uv.trans_ne one_ne_zero))
    refine ⟨!![V 0 1,0;0,1],!![U 1 0,0;0,1],?_,?_,.inr ?_⟩
    · simpa [det_fin_two] using left_ne_zero_of_mul (uv.trans_ne one_ne_zero)
    · simpa [det_fin_two] using right_ne_zero_of_mul (uv.trans_ne one_ne_zero)
    intro P
    have a := rel P
    have b := rel' P
    rw [u,zero_mul,add_zero] at a
    rw [v,mul_zero,zero_add] at b
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [mul_apply,Fin.sum_univ_two] <;> simp [(he P).1,(he P).2.1]
    · linear_combination -P 0 0 * uv
    · linear_combination V 0 1 * a - f P 0 1 * uv
    · linear_combination U 1 0 * b - f P 1 0 * uv
  · rw [u,mul_zero,zero_add] at uv
    have v := (mul_eq_zero.mp hV).resolve_right (right_ne_zero_of_mul (uv.trans_ne one_ne_zero))
    refine ⟨!![U 0 1,0;0,1],!![V 1 0,0;0,1],?_,?_,.inl ?_⟩
    · simpa [det_fin_two] using left_ne_zero_of_mul (uv.trans_ne one_ne_zero)
    · simpa [det_fin_two] using right_ne_zero_of_mul (uv.trans_ne one_ne_zero)
    intro P
    have a := rel P
    have b := rel' P
    rw [u,mul_zero,zero_add] at a
    rw [v,zero_mul,add_zero] at b
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [mul_apply,Fin.sum_univ_two] <;> simp [(he P).1,(he P).2.1]
    · linear_combination -P 0 0 * uv
    · linear_combination U 0 1 * b - f P 0 1 * uv
    · linear_combination V 1 0 * a - f P 1 0 * uv


theorem det_similitude_two {φ : M K ≃ₗ[K] M K} (h : Similitude φ) :
    ∃ L R : M K, L.det ≠ 0 ∧ R.det ≠ 0 ∧
      ((∀ P, φ P = L * P * R) ∨ ∀ P, φ P = L * P.transpose * R) := by
  obtain ⟨c,hc,hd⟩ := h
  obtain ⟨A,B,h₀,h₁,he⟩ := normalize_pair (φ (e₀ K)) (φ (e₁ K))
    (by rw [hd];simp [e₀,det_fin_two]) (by rw [hd];simp [e₁,det_fin_two])
  have eq : e₀ K + e₁ K = 1 := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [e₀,e₁]
  have det : A.det * B.det = c := by
    rw [← det_mul,he,← map_add,eq,hd,det_one,mul_one]
  have hA := left_ne_zero_of_mul (det.trans_ne hc)
  have hB := right_ne_zero_of_mul (det.trans_ne hc)
  let f : M K →ₗ[K] M K :=
    { toFun := fun X => A⁻¹ * φ X * B⁻¹
      map_add' := by intros;rw [map_add,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros;simp }
  have hdet (P) : (f P).det = P.det := by
    change (A⁻¹ * φ P * B⁻¹).det = P.det
    rw [det_mul,det_mul,det_nonsing_inv,det_nonsing_inv,hd,Ring.inverse_eq_inv,
      Ring.inverse_eq_inv,← det]
    field_simp
  have fix (P) (h : A * P * B = φ P) : f P = P := by
    change A⁻¹ * φ P * B⁻¹ = P
    rw [← h,Matrix.mul_assoc A, A.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr hA),
       B.mul_nonsing_inv_cancel_right _ (isUnit_iff_ne_zero.mpr hB)]
  obtain ⟨D,E,hD,hE,hs⟩ := normalized_shape f hdet (fix _ h₀) (fix _ h₁)
  have undo (P) : φ P = A * f P * B := by
    change _ = A * (A⁻¹ * φ P * B⁻¹) * B
    rw [← Matrix.mul_assoc A,← Matrix.mul_assoc A, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mul,B.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hB)]
  refine ⟨A * D,E * B,by rw [det_mul];exact mul_ne_zero hA hD,
    by rw [det_mul];exact mul_ne_zero hE hB,?_⟩
  rcases hs with hs|hs
  · left;intro P;rw [undo,hs];simp only [Matrix.mul_assoc]
  · right;intro P;rw [undo,hs];simp only [Matrix.mul_assoc]

end IrreducibleTensorCenters.Two
