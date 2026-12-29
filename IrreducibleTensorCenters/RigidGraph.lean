module

public import IrreducibleTensorCenters.RigidGrid
import Mathlib.Tactic.LinearCombination

/-! # The polar relation with a surjective first projection -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
namespace Two
open Matrix Module Submodule
variable {K : Type} [Field K]

def Similitude (φ : M K ≃ₗ[K] M K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ P : M K, (φ P).det = c * P.det

theorem dim_two : finrank K (M K) = 4 := by simp [M,finrank_matrix]

theorem polar_nondeg {P : M K} (h : ∀ R, detPolar P R = 0) : P = 0 := by
  have h₁ := h !![1,0;0,0]
  have h₂ := h !![0,1;0,0]
  have h₃ := h !![0,0;1,0]
  have h₄ := h !![0,0;0,1]
  simp [detPolar,det_fin_two] at h₁ h₂ h₃ h₄
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply,Fin.zero_eta,Fin.isValue,
    Fin.mk_one] <;> first
    | linear_combination h₁
    | linear_combination -h₂
    | linear_combination -h₃
    | linear_combination h₄

def pairing : LinearMap.BilinForm K (M K) := by
  refine LinearMap.mk₂ K detPolar ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [detPolar,det_fin_two,Matrix.add_apply, Matrix.smul_apply,smul_eq_mul]
    ring

theorem polar_graph {α : Type} (P R : α → M K) {c : K} (hc : c ≠ 0)
    (hs : span K (Set.range P) = ⊤)
    (hd : ∀ x, (R x).det = c * (P x).det)
    (hp : ∀ x y, detPolar (R x) (R y) = c * detPolar (P x) (P y)) :
    ∃ φ : M K ≃ₗ[K] M K, (∀ x, φ (P x) = R x) ∧ ∀ X, (φ X).det = c * X.det := by
  let D := span K (Set.range (fun x => (P x,R x)))
  let f := (LinearMap.fst K (M K) (M K)).domRestrict D
  let g := (LinearMap.snd K (M K) (M K)).domRestrict D
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,subset_span ⟨x,rfl⟩⟩,rfl⟩
  have hrel (u : M K × M K) (hu : u ∈ D) (v : M K × M K) (hv : v ∈ D) :
      pairing u.2 v.2 = c * pairing u.1 v.1 := by
    induction hu using span_induction with
    | mem u hu =>
      obtain ⟨x,rfl⟩ := hu
      induction hv using span_induction with
      | mem v hv => obtain ⟨y,rfl⟩ := hv; exact hp x y
      | zero => simp
      | add v w _ _ hv hw => simp [hv,hw,mul_add]
      | smul a v _ hv => simp [hv,mul_left_comm]
    | zero => simp
    | add u w _ _ h₁ h₂ => simp [h₁,h₂,mul_add]
    | smul a u _ h₁ => simp [h₁,mul_left_comm]
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    change u.val.2 = 0 at hu
    apply Subtype.ext
    exact Prod.ext (polar_nondeg (fun y => by
      obtain ⟨v,rfl⟩ := hf y
      have t := hrel _ u.property _ v.property
      rw [hu,map_zero,LinearMap.zero_apply] at t
      exact (mul_eq_zero.mp t.symm).resolve_left hc)) hu
  have eq : finrank K D = finrank K (M K) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hg)
      (LinearMap.finrank_le_finrank_of_surjective hf)
  have h1 : Function.Bijective f := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hf,hf⟩
  have h2 : Function.Bijective g := ⟨hg,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hg⟩
  let φ := (LinearEquiv.ofBijective f h1).symm.trans (LinearEquiv.ofBijective g h2)
  have hφ (u : D) : φ (f u) = g u := by
    exact congrArg g ((LinearEquiv.ofBijective f h1).symm_apply_apply u)
  refine ⟨φ,fun x => hφ ⟨_,subset_span ⟨x,rfl⟩⟩,fun X => ?_⟩
  obtain ⟨u,rfl⟩ := hf X
  rw [hφ]
  suffices ∀ u ∈ D, u.2.det = c * u.1.det from this _ u.property
  intro p hu
  induction hu using span_induction with
  | mem p h => obtain ⟨x,rfl⟩ := h; exact hd x
  | zero => simp
  | add p q h k hi hj =>
    have t : detPolar p.2 q.2 = c * detPolar p.1 q.1 := hrel _ h _ k
    simp only [detPolar] at t
    simp only [Prod.snd_add,Prod.fst_add]
    linear_combination t + hi + hj
  | smul a x _ hx => simp [hx,mul_left_comm]

theorem rescale {P Q : M K} {c : K} (h : P.det * Q.det = c) (hq : Q.det ≠ 0) :
    P.det • Q = c • Q⁻¹.adjugate := by
  let : Invertible Q := invertibleOfIsUnitDet Q (isUnit_iff_ne_zero.mpr hq)
  have hz : Q.det • Q⁻¹.adjugate = Q := by
    simpa only [inv_def Q⁻¹, det_nonsing_inv, Ring.inverse_eq_inv, inv_inv] using
      inv_inv_of_invertible Q
  rw [← h,mul_smul,hz]

theorem scaled_graph {α : Type} (P Q : α → M K) {c : K} (hc : c ≠ 0)
    (hs : span K (Set.range P) = ⊤)
    (hd : ∀ x, (P x).det * (Q x).det = c)
    (hp : ∀ x y, detPolar (P x) (P y) = c * detPolar (Q x)⁻¹ (Q y)⁻¹) :
    ∃ φ : M K ≃ₗ[K] M K, Similitude φ ∧ ∀ x, φ (P x) = (P x).det • Q x := by
  let R (x) := (P x).det • Q x
  have det (x) : (R x).det = c * (P x).det := by
    unfold R
    rw [det_smul,Fintype.card_fin,← hd x]
    ring
  have polar (x y) : detPolar (R x) (R y) = c * detPolar (P x) (P y) := by
    have eq (z) : R z = c • (Q z)⁻¹.adjugate :=
      rescale (hd z) (right_ne_zero_of_mul ((hd z).trans_ne hc))
    rw [eq,eq,hp,← detPolar_adjugate (Q x)⁻¹ (Q y)⁻¹]
    change pairing _ _ = c * (c * pairing _ _)
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  obtain ⟨φ,e,h⟩ := polar_graph P R hc hs det polar
  exact ⟨φ,⟨c,hc,h⟩,e⟩

end Two
end IrreducibleTensorCenters
