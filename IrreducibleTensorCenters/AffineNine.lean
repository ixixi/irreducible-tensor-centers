module

public import IrreducibleTensorCenters.AffineQuadratic
public import IrreducibleTensorCenters.MatrixDet
import Mathlib.Tactic.LinearCombination

/-! # The determinant pairing in four binary factors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Two
open scoped Kronecker

variable {K : Type} [Field K]

namespace Quad

private def form (c : K) : LinearMap.BilinForm K (M K × M K) := by
  refine LinearMap.mk₂ K (fun x y => detPolar x.1 y.1 - c * detPolar x.2 y.2) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [detPolar,det_fin_two,Matrix.add_apply, Matrix.smul_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst,Prod.smul_snd, smul_eq_mul]
    ring

private theorem left {c : K} (hc : c ≠ 0) (x : M K × M K) (h : ∀ y, form c x y = 0) :
    x = 0 := by
  have hp (y : M K) : detPolar x.1 y = 0 := by
    have e : detPolar x.1 y - c * detPolar x.2 0 = 0 := h (y,0)
    simpa [detPolar] using e
  have hq (y : M K) : detPolar x.2 y = 0 := by
    have e : detPolar x.1 0 - c * detPolar x.2 y = 0 := h (0,y)
    rw [hp,zero_sub,neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hc
  have zero (A : M K) (ha : ∀ y, detPolar A y = 0) : A = 0 := by
    have h₁ := ha !![1,0;0,0]
    have h₂ := ha !![0,1;0,0]
    have h₃ := ha !![0,0;1,0]
    have h₄ := ha !![0,0;0,1]
    simp [detPolar,det_fin_two] at h₁ h₂ h₃ h₄
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply,Fin.zero_eta,Fin.isValue,
      Fin.mk_one] <;> first
      | linear_combination h₁
      | linear_combination -h₂
      | linear_combination -h₃
      | linear_combination h₄
  exact Prod.ext (zero _ hp) (zero _ hq)

private theorem nondeg {c : K} (hc : c ≠ 0) : (form c).Nondegenerate := by
  refine ⟨left hc, ?_⟩
  intro x h
  apply left hc
  intro y
  have e : form c x y = form c y x := by
    simp only [form, LinearMap.mk₂_apply,detPolar,add_comm x.1 y.1,add_comm x.2 y.2]
    ring
  exact e.trans (h y)

private theorem adj_add (A B : M K) : (A+B).adjugate = A.adjugate + B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]

private theorem adj_smul (t : K) (A : M K) : (t • A).adjugate = t • A.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

/-- On the diagonal, the last coordinate is the denominator. -/
private def hom :
    (M K × M K) →ₗ[K] (M K × M K) →ₗ[K] (Matrix Ix Ix K × K) := by
  refine LinearMap.mk₂ K (fun x y =>
    (x.1 ⊗ₖ y.2.adjugate, x.2 0 0 * y.2 1 1 - x.2 0 1 * y.2 1 0)) ?_ ?_ ?_ ?_
  all_goals
    intros
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        adj_add,adj_smul,kronecker_add,kronecker_smul,add_kronecker,smul_kronecker]
    · simp only [Prod.snd_add,Prod.smul_snd,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      ring

private theorem normalize (P Q : M K) (hq : Q.det ≠ 0) :
    Q.det • hom (P,Q⁻¹) (P,Q⁻¹) = (P ⊗ₖ Q,(1 : K)) := by
  let : Invertible Q := invertibleOfIsUnitDet Q (isUnit_iff_ne_zero.mpr hq)
  have hz : Q.det • Q⁻¹.adjugate = Q := by
    simpa only [inv_def Q⁻¹, det_nonsing_inv, Ring.inverse_eq_inv, inv_inv] using
      inv_inv_of_invertible Q
  apply Prod.ext
  · change Q.det • (P ⊗ₖ Q⁻¹.adjugate) = P ⊗ₖ Q
    rw [← kronecker_smul, hz]
  · change Q.det * (Q⁻¹ 0 0 * Q⁻¹ 1 1 - Q⁻¹ 0 1 * Q⁻¹ 1 0) = 1
    rw [← det_fin_two,det_nonsing_inv,Ring.inverse_eq_inv,mul_inv_cancel₀ hq]

/-- The polar identity alone suffices once the second matrices are invertible. -/
theorem bound {α : Type} (P Q : α → M K)
    (hq : ∀ a, (Q a).det ≠ 0) (c : K) (hc : c ≠ 0)
    (hb : ∀ a b, detPolar (P a) (P b) = c * detPolar (Q a)⁻¹ (Q b)⁻¹) :
    finrank K (diffSpan K (Set.range (fun a => (P a) ⊗ₖ (Q a)))) ≤ 9 := by
  let g (a : α) := (P a,(Q a)⁻¹)
  have hdim : finrank K (M K × M K) = 8 := by
    simp [finrank_prod, M, finrank_matrix]
  have hl := four (form c) (nondeg hc) hdim g (fun a b => sub_eq_zero.mpr (hb a b))
  obtain ⟨Z,hz,hm⟩ := ten hom _ hl
  apply drop_one _ Z hz
  rintro _ ⟨a,rfl⟩
  rw [← normalize _ _ (hq a)]
  exact Z.smul_mem _ (hm (g a) (Submodule.subset_span ⟨a,rfl⟩))

end Quad

theorem nine_bound {α : Type} (P Q : α → M K) (_hp : ∀ a, (P a).det ≠ 0)
    (hq : ∀ a, (Q a).det ≠ 0) (c : K) (hc : c ≠ 0)
    (_hd : ∀ a, (P a).det * (Q a).det = c)
    (hb : ∀ a b, detPolar (P a) (P b) = c * detPolar (Q a)⁻¹ (Q b)⁻¹) :
    finrank K (diffSpan K (Set.range (fun a => (P a) ⊗ₖ (Q a)))) ≤ 9 :=
  Quad.bound P Q hq c hc hb

end IrreducibleTensorCenters
