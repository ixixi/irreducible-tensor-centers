module

public import IrreducibleTensorCenters.Closure

/-! # Removing a fixed factor -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {i : ι}

def CutContraction (L : Arr n K →ₗ[K] Arr n K) : Prop :=
  ∀ I x, (flat I (L x)).rank ≤ (flat I x).rank

theorem CutContraction.condition {L : Arr n K →ₗ[K] Arr n K}
    (h : CutContraction L) (hb : ConditionB S) : ConditionB (L '' S) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ I
  rw [← map_sub]
  exact (h _ _).trans (hb _ hx _ hy I)

theorem CutContraction.center {L : Arr n K →ₗ[K] Arr n K}
    (h : CutContraction L) (hc : ∃ D, IsCenter S D) : ∃ D, IsCenter (L '' S) D := by
  obtain ⟨D,hD⟩ := hc
  refine ⟨L D,?_⟩
  rintro _ ⟨x,hx,rfl⟩ I
  rw [← map_sub]
  exact (h _ _).trans (hD _ hx I)

theorem slice_contraction (J : Finset ι) (b : Word n) :
    CutContraction (slice J b : Arr n K →ₗ[K] Arr n K) := by
  intro I x
  have eq : flat I (slice J b x) = (flat I x).submatrix (fun a => splice J a b)
      (fun a => splice J a b) := by
    ext a c
    simp only [flat_apply,slice_apply,submatrix_apply]
    congr 1
    funext j
    by_cases hi : j ∈ I <;> by_cases hj : j ∈ J <;> simp [splice,hi,hj]
  rw [eq]
  exact rank_submatrix_le _ _ _

def insertFactor (u : Arr n K) : Arr n K →ₗ[K] Arr n K where
  toFun x := fun a => u a * x a
  map_add' := by intros;funext a;exact mul_add _ _ _
  map_smul' := by intros;funext a;exact mul_left_comm _ _ _

theorem insertFactor_contraction {u : Arr n K} (hu : u ∈ cutSupport S {i}) :
    CutContraction (insertFactor u) := by
  classical
  intro I x
  by_cases h : i ∈ I
  · have eq : flat I (insertFactor u x) = diagonal u * flat I x := by
      ext a b
      rw [diagonal_mul]
      change u (splice I a b) * _ = u a * _
      have e : splice {i} a (splice I a b) = splice I a b := by
        funext j
        by_cases hj : j = i
        · subst j; simp [splice,h]
        · simp [splice,hj]
      have t := cutSupport_const hu a (splice I a b)
      rw [e] at t
      rw [t];rfl
    rw [eq]
    exact rank_mul_le_right _ _
  · have eq : flat I (insertFactor u x) = flat I x * diagonal u := by
      ext a b
      rw [mul_diagonal]
      change u (splice I a b) * _ = _ * u b
      have e : splice {i} b (splice I a b) = splice I a b := by
        funext j
        by_cases hj : j = i
        · subst j; simp [splice,h]
        · simp [splice,hj]
      have t := cutSupport_const hu b (splice I a b)
      rw [e] at t
      rw [t,mul_comm];rfl
    rw [eq]
    exact rank_mul_le_left _ _

theorem fixed_inverse (h : legDim S i = 1) {b : Word n}
    (hp : ∃ u ∈ cutSupport S {i}, u b ≠ 0) :
    ∃ u ∈ cutSupport S {i},
      ∀ z ∈ diffSpan K S, insertFactor u (slice ({i}ᶜ) b z) = z := by
  unfold legDim at h
  obtain ⟨u,hu,hb⟩ := hp
  have ne : u ≠ 0 := fun e => hb (congrFun e b)
  have he : K ∙ u = cutSupport S {i} := eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hu) (by rw [finrank_span_singleton ne,h])
  refine ⟨(u b)⁻¹ • u,smul_mem _ _ hu,?_⟩
  intro z hz
  funext a
  have ha := slice_support hz {i} a
  rw [← he,mem_span_singleton] at ha
  obtain ⟨r,hr⟩ := ha
  have eq : splice ({i}ᶜ) a b = splice {i} b a := by funext j;simp [splice,ite_not]
  have e₁ := congrFun hr a
  have e₂ := congrFun hr b
  simp only [Pi.smul_apply,smul_eq_mul,slice_apply,splice_self] at e₁ e₂
  change (u b)⁻¹ * u a * z (splice ({i}ᶜ) a b) = z a
  rw [eq,← e₂,← e₁,mul_mul_mul_comm,mul_comm (u a),mul_assoc,mul_left_comm (u b)⁻¹ r,inv_mul_cancel_left₀ hb]

theorem fixed_factor (h : legDim S i = 1) {x₀ : Arr n K} (hx : x₀ ∈ S)
    {b : Word n} (hp : ∃ u ∈ cutSupport S {i}, u b ≠ 0) :
    let R := slice ({i}ᶜ) b '' ((fun x => x-x₀) '' S)
    (ConditionB R ↔ ConditionB S) ∧
      ((∃ D, IsCenter R D) ↔ ∃ D, IsCenter S D) := by
  obtain ⟨u,hu,e⟩ := fixed_inverse h hp
  let F := fun x : Arr n K => x-x₀
  let L := slice ({i}ᶜ) b (K := K)
  have eq : insertFactor u '' (L '' (F '' S)) = F '' S := by
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr (fun x h' => e _ (sub_mem_diffSpan K h' hx))
  have hL := slice_contraction (K := K) ({i}ᶜ) b
  have hU := insertFactor_contraction hu
  have ea : ConditionB (F '' S) ↔ ConditionB S := by
    constructor
    · intro h' x h₁ y h₂ I
      simpa only [F,sub_sub_sub_cancel_right] using h' _ ⟨x,h₁,rfl⟩ _ ⟨y,h₂,rfl⟩ I
    · rintro h' _ ⟨x,h₁,rfl⟩ _ ⟨y,h₂,rfl⟩ I
      unfold F
      rw [sub_sub_sub_cancel_right]
      exact h' _ h₁ _ h₂ I
  have ec : (∃ D, IsCenter (F '' S) D) ↔ ∃ D, IsCenter S D := by
    constructor
    · rintro ⟨D,hD⟩
      refine ⟨D+x₀,(center_translate_iff S x₀ (D+x₀)).mp ?_⟩
      rw [add_sub_cancel_right]
      exact hD
    · rintro ⟨D,hD⟩
      exact ⟨D-x₀,(center_translate_iff _ _ _).mpr hD⟩
  refine ⟨⟨fun h' => ea.mp ?_,fun h' => hL.condition (ea.mpr h')⟩,
    ⟨fun h' => ec.mp ?_,fun h' => hL.center (ec.mpr h')⟩⟩
  · rw [← eq];exact hU.condition h'
  · rw [← eq];exact hU.center h'

end IrreducibleTensorCenters
