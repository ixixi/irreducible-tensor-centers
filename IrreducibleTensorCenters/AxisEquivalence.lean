module

public import IrreducibleTensorCenters.ExtremalInvariant

/-! # Injections on the axes, corresponding cuts and centers -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Matrix
variable {ι κ ν K : Type} [Field K] [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
  {n : ι → ℕ} {m : κ → ℕ} {l : ν → ℕ}

variable (σ : κ ≃ ι) (A : (j : κ) → Matrix (Fin (m j)) (Fin (n (σ j))) K)

omit [DecidableEq ν] in
/-- Composition contracts the intermediate word one letter at a time. -/
theorem axisMap_comp (τ : ν ≃ κ) (U : (k : ν) → Matrix (Fin (l k)) (Fin (m (τ k))) K)
    (w : Arr n K) : axisMap τ U (axisMap σ A w) =
      axisMap (τ.trans σ) (fun k => U k * A (τ k)) w := by
  classical
  funext x
  change (∑ y : Word m, (∏ k, U k (x k) (y (τ k))) *
    ∑ z : Word n, (∏ j, A j (y j) (z (σ j))) * w z) =
    ∑ z : Word n, (∏ k, (U k * A (τ k)) (x k) (z (σ (τ k)))) * w z
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [Matrix.mul_apply]
  rw [Fintype.prod_sum,← Equiv.sum_comp (Equiv.piCongrLeft (fun j => Fin (m j)) τ)]
  apply sum_congr rfl
  intro y _
  rw [← Equiv.prod_comp τ (fun j => A j ((Equiv.piCongrLeft (fun j => Fin (m j)) τ y) j)
    (z (σ j))),← Finset.prod_mul_distrib]
  simp only [Equiv.piCongrLeft_apply_apply]

theorem axisMap_leftInverse (hA : ∀ j, Function.Injective (A j).mulVec) :
    ∃ B : (i : ι) → Matrix (Fin (n i)) (Fin (m (σ.symm i))) K,
      Function.LeftInverse (axisMap σ.symm B) (axisMap σ A) := by
  classical
  have hb (i : ι) : ∃ B : Matrix (Fin (n i)) (Fin (m (σ.symm i))) K,
      ∀ x z : Word n, (B * A (σ.symm i)) (x i) (z (σ (σ.symm i))) =
        if x i = z i then 1 else 0 := by
    generalize he : σ.symm i = j
    have hi : i = σ j := by rw [← he,σ.apply_symm_apply]
    subst i
    obtain ⟨g,hg⟩ := (A j).mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hA j))
    refine ⟨LinearMap.toMatrix' g,fun x z => ?_⟩
    change (LinearMap.toMatrix' g *ᵥ (A j).col (z (σ j))) (x (σ j)) = _
    rw [LinearMap.toMatrix'_mulVec,← Matrix.mulVec_single_one]
    have eq := DFunLike.congr_fun hg (Pi.single (z (σ j)) 1)
    change g (A j *ᵥ Pi.single (z (σ j)) 1) = Pi.single (z (σ j)) 1 at eq
    rw [eq]
    simp [Pi.single_apply]
  choose B hB using hb
  refine ⟨B,fun w => ?_⟩
  rw [axisMap_comp]
  funext x
  change (∑ z : Word n, (∏ i, (B i * A (σ.symm i)) (x i) (z (σ (σ.symm i)))) * w z) = w x
  simp_rw [hB,Finset.prod_boole]
  simp [← funext_iff]

theorem axisMap_injective (hA : ∀ j, Function.Injective (A j).mulVec) :
    Function.Injective (axisMap σ A) := by
  obtain ⟨_,h⟩ := axisMap_leftInverse σ A hA
  exact h.injective

theorem axisMap_inverse (hA : ∀ j, Function.Injective (A j).mulVec)
    (hs : ∀ j, m j = n (σ j)) :
    ∃ B : (i : ι) → Matrix (Fin (n i)) (Fin (m (σ.symm i))) K,
      Function.LeftInverse (axisMap σ.symm B) (axisMap σ A) ∧
      Function.RightInverse (axisMap σ.symm B) (axisMap σ A) := by
  obtain ⟨B,h⟩ := axisMap_leftInverse σ A hA
  have ed : Module.finrank K (Arr n K) = Module.finrank K (Arr m K) := by
    simp only [Arr,Module.finrank_pi,Word,Fintype.card_pi,Fintype.card_fin]
    rw [← Equiv.prod_comp σ n]
    exact prod_congr rfl fun j _ => (hs j).symm
  exact ⟨B,h,h.rightInverse_of_surjective
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank ed).mp h.injective)⟩

theorem rank_axisMap_le (w : Arr n K) (J : Finset κ) :
    (flat J (axisMap σ A w)).rank ≤ (flat (J.image σ) w).rank := by
  cases isEmpty_or_nonempty (Word n) with
  | inl h =>
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw,map_zero,show flat J (0 : Arr m K) = 0 from rfl,Matrix.rank_zero]
    exact Nat.zero_le _
  | inr h => exact rank_axisMap σ A h.some w J

theorem rank_axisMap_eq (hA : ∀ j, Function.Injective (A j).mulVec)
    (w : Arr n K) (J : Finset κ) :
    (flat J (axisMap σ A w)).rank = (flat (J.image σ) w).rank := by
  obtain ⟨B,hB⟩ := axisMap_leftInverse σ A hA
  refine le_antisymm (rank_axisMap_le σ A w J) ?_
  have h := rank_axisMap_le σ.symm B (axisMap σ A w) (J.image σ)
  rw [hB w] at h
  simpa [image_image,Function.comp_def] using h

theorem rank_axisMap_sub_eq (hA : ∀ j, Function.Injective (A j).mulVec)
    (D : Arr m K) (x y : Arr n K) (J : Finset κ) :
    (flat J ((axisMap σ A x - D) - (axisMap σ A y - D))).rank =
    (flat (J.image σ) (x-y)).rank := by
  rw [sub_sub_sub_cancel_right,← map_sub,rank_axisMap_eq σ A hA]

theorem simple_axisMap {w : Arr n K} (h : IsSimple w) : IsSimple (axisMap σ A w) :=
  fun J => (rank_axisMap_le σ A w J).trans (h _)

theorem simple_axisMap_iff (hA : ∀ j, Function.Injective (A j).mulVec)
    (w : Arr n K) : IsSimple (axisMap σ A w) ↔ IsSimple w := by
  obtain ⟨B,hB⟩ := axisMap_leftInverse σ A hA
  exact ⟨fun h => hB w ▸ simple_axisMap σ.symm B h,simple_axisMap σ A⟩

theorem center_axisMap_iff (hA : ∀ j, Function.Injective (A j).mulVec)
    (S : Set (Arr n K)) (D : Arr m K) (E : Arr n K) :
    IsCenter ((fun x => axisMap σ A x - D) '' S) (axisMap σ A E - D) ↔ IsCenter S E := by
  constructor
  · intro h x hx
    have t := h _ (Set.mem_image_of_mem _ hx)
    rwa [sub_sub_sub_cancel_right,← map_sub,simple_axisMap_iff σ A hA] at t
  · rintro h _ ⟨x,hx,rfl⟩
    rw [sub_sub_sub_cancel_right,← map_sub]
    exact simple_axisMap σ A (h x hx)

/-- A center in the larger space need not lie in the affine image. -/
theorem exists_center_axisMap_iff (hA : ∀ j, Function.Injective (A j).mulVec)
    (S : Set (Arr n K)) (D : Arr m K) :
    (∃ F, IsCenter ((fun x => axisMap σ A x - D) '' S) F) ↔ ∃ E, IsCenter S E := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨B,hB⟩ := axisMap_leftInverse σ A hA
    refine ⟨axisMap σ.symm B (D+F),fun x hx => ?_⟩
    have hs := simple_axisMap σ.symm B (hF _ (Set.mem_image_of_mem _ hx))
    rwa [sub_sub, map_sub,hB x] at hs
  · rintro ⟨E,hE⟩
    exact ⟨_,(center_axisMap_iff σ A hA S D E).mpr hE⟩

theorem condition_axisMap_iff (hA : ∀ j, Function.Injective (A j).mulVec)
    (S : Set (Arr n K)) (D : Arr m K) :
    ConditionB ((fun x => axisMap σ A x - D) '' S) ↔ ConditionB S := by
  constructor
  · intro h x hx y hy I
    have t := h _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy) (I.image σ.symm)
    rw [rank_axisMap_sub_eq σ A hA] at t
    simpa [image_image,Function.comp_def] using t
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ J
    rw [rank_axisMap_sub_eq σ A hA]
    exact h x hx y hy _

omit [DecidableEq κ] in
theorem diffSpan_axisMap (S : Set (Arr n K)) (D : Arr m K) :
    diffSpan K ((fun x => axisMap σ A x - D) '' S) = (diffSpan K S).map (axisMap σ A) := by
  have he : (fun x => axisMap σ A x - D) '' S =
      (fun x => x-D) '' (axisMap σ A '' S) := by rw [Set.image_image]
  rw [he,diffSpan_translate,diffSpan_image]

theorem finrank_axisMap (hA : ∀ j, Function.Injective (A j).mulVec)
    (S : Set (Arr n K)) (D : Arr m K) :
    Module.finrank K (diffSpan K ((fun x => axisMap σ A x - D) '' S)) =
      Module.finrank K (diffSpan K S) := by
  rw [diffSpan_axisMap]
  exact (Submodule.equivMapOfInjective (axisMap σ A) (axisMap_injective σ A hA) (diffSpan K S)).finrank_eq.symm

theorem detects_axisMap_iff (hA : ∀ j, Function.Injective (A j).mulVec)
    (S : Set (Arr n K)) (D : Arr m K) (J : Finset κ) :
    Detects ((fun x => axisMap σ A x - D) '' S) J ↔ Detects S (J.image σ) := by
  unfold Detects
  rw [diffSpan_axisMap]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,hr⟩
    exact ⟨w,hw,by rwa [rank_axisMap_eq σ A hA] at hr⟩
  · rintro ⟨w,hw,hr⟩
    exact ⟨_,⟨w,hw,rfl⟩,by rwa [rank_axisMap_eq σ A hA]⟩

theorem axisMap_identity (w : Arr n K) :
    axisMap (m := n) (n := n) (Equiv.refl ι) (fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) K)) w = w := by
  classical
  funext x
  change (∑ z : Word n, (∏ i, (1 : Matrix (Fin (n i)) (Fin (n i)) K) (x i) (z i)) * w z)
    = w x
  simp_rw [Matrix.one_apply,Finset.prod_boole]
  simp [← funext_iff]

omit [DecidableEq ν] in
theorem axisMap_affine_comp (hA : ∀ j, Function.Injective (A j).mulVec)
    (τ : ν ≃ κ) (U : (k : ν) → Matrix (Fin (l k)) (Fin (m (τ k))) K)
    (hU : ∀ k, Function.Injective (U k).mulVec) (D : Arr m K) (E : Arr l K) :
    (∀ k, Function.Injective (U k * A (τ k)).mulVec) ∧
    ∀ w : Arr n K, axisMap τ U (axisMap σ A w - D) - E =
      axisMap (τ.trans σ) (fun k => U k * A (τ k)) w - (axisMap τ U D + E) := by
  constructor
  · intro k x y h
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    exact hA (τ k) (hU k h)
  · intro w
    rw [map_sub,axisMap_comp,sub_sub]

end IrreducibleTensorCenters
