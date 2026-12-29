module

public import IrreducibleTensorCenters.DimensionInsert

/-! # Arbitrary fixed factors preserve corresponding ranks and centers -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FixedInsertion
open Matrix Finset Function
variable {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {m : κ → ℕ}
  (e : ι ↪ κ) (v : (j : κ) → Fin (m j) → K)

def restrictCut (J : Finset κ) : Finset ι := univ.filter (fun i => e i ∈ J)

omit [Fintype κ] in
theorem restrictCut_image (I : Finset ι) : restrictCut e (I.image e) = I := by
  ext i
  simp [restrictCut,e.injective.mem_finset_image]

theorem rank_insertFactors_le (x : Arr (fun i => m (e i)) K) (J : Finset κ) :
    (flat J (insertFactors e v x)).rank ≤ (flat (restrictCut e J) x).rank := by
  let s := (univ.image e)ᶜ
  let r (a : Word m) := fun i => a (e i)
  let l (a : Word m) := ∏ j ∈ s with j ∈ J, v j (a j)
  let t (a : Word m) := ∏ j ∈ s with j ∉ J, v j (a j)
  have he : flat J (insertFactors e v x) = diagonal l *
      (flat (restrictCut e J) x).submatrix r r * diagonal t := by
    ext a b
    rw [mul_diagonal,diagonal_mul,submatrix_apply,flat_apply,flat_apply]
    have hr : r (splice J a b) = splice (restrictCut e J) (r a) (r b) := by
      funext i; simp [r,splice,restrictCut]
    have hl : (∏ j ∈ s with j ∈ J, v j (splice J a b j)) = l a := by
      exact prod_congr rfl fun j hj => by simp [splice,(mem_filter.mp hj).2]
    have ht : (∏ j ∈ s with j ∉ J, v j (splice J a b j)) = t b := by
      exact prod_congr rfl fun j hj => by simp [splice,(mem_filter.mp hj).2]
    change x (r (splice J a b)) * (∏ j ∈ s, v j (splice J a b j)) = _
    rw [hr,← prod_filter_mul_prod_filter_not s (fun j => j ∈ J),hl,ht]
    ac_rfl
  rw [he]
  exact (rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))

/-- A single normalized coordinate contraction works on every cut, including
for tensors outside the image of the insertion. -/
theorem contraction (hv : ∀ j ∉ Set.range e, v j ≠ 0) :
    ∃ L : Arr m K →ₗ[K] Arr (fun i => m (e i)) K,
      LeftInverse L (insertFactors e v) ∧ ∀ (y : Arr m K) (J : Finset κ),
      (flat (restrictCut e J) (L y)).rank ≤ (flat J y).rank := by
  classical
  let n := fun i => m (e i)
  have pick (j : κ) : ∃ (f : Word n → Fin (m j)) (p : K), p ≠ 0 ∧
      (∀ i (h : e i = j) (a : Word n), f a = Fin.cast (congrArg m h) (a i)) ∧
      (j ∉ Set.range e → ∀ a b, f a = f b ∧ v j (f a) = p) := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨fun a => a i,1,one_ne_zero,fun k hk a => by obtain rfl := e.injective hk; rfl,
        fun h => (h ⟨i,rfl⟩).elim⟩
    obtain ⟨z,hz⟩ := Function.ne_iff.mp (hv j hj)
    exact ⟨fun _ => z,v j z,hz,fun k hk => (hj ⟨k,hk⟩).elim,fun _ _ _ => ⟨rfl,rfl⟩⟩
  choose f p hp using pick
  let r (a : Word n) : Word m := fun j => f j a
  let c := ∏ j ∈ (univ.image e)ᶜ, p j
  have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (hp j).1
  have hr (a : Word n) (i) : r a (e i) = a i := (hp (e i)).2.1 i rfl a
  let L : Arr m K →ₗ[K] Arr n K :=
    { toFun := fun y a => c⁻¹ * y (r a)
      map_add' := by intros;funext; simp [mul_add]
      map_smul' := by intros;funext; simp [mul_left_comm] }
  refine ⟨L,fun x => ?_,fun y J => ?_⟩
  · funext a
    have ha : (fun i => r a (e i)) = a := funext (hr a)
    have ht : ∏ j ∈ (univ.image e)ᶜ, v j (r a j) = c :=
      prod_congr rfl fun j hj => ((hp j).2.2 (by simpa using hj) a a).2
    change c⁻¹ * (x (fun i => r a (e i)) * ∏ j ∈ (univ.image e)ᶜ, v j (r a j)) = x a
    rw [ha,ht,mul_comm (x a),inv_mul_cancel_left₀ hc]
  · have hs (a b : Word n) : r (splice (restrictCut e J) a b) = splice J (r a) (r b) := by
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := hj
        simp only [hr,splice,restrictCut,mem_filter,mem_univ,true_and]
      · by_cases h : j ∈ J
        · rw [splice,ite_eq_left h]
          exact ((hp j).2.2 hj _ _).1
        rw [splice,ite_eq_right h]
        exact ((hp j).2.2 hj _ _).1
    have eq : flat (restrictCut e J) (L y) =
        diagonal (fun _ => c⁻¹) * (flat J y).submatrix r r := by
      ext a b
      rw [diagonal_mul,submatrix_apply,flat_apply,flat_apply]
      exact congrArg (fun u => c⁻¹ * y u) (hs a b)
    rw [eq]
    exact (rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _)

theorem rank_insertFactors (hv : ∀ j ∉ Set.range e, v j ≠ 0)
    (x : Arr (fun i => m (e i)) K) (J : Finset κ) :
    (flat J (insertFactors e v x)).rank = (flat (restrictCut e J) x).rank := by
  obtain ⟨L,h,hL⟩ := contraction e v hv
  have hl := hL (insertFactors e v x) J
  rw [h x] at hl
  exact le_antisymm (rank_insertFactors_le e v x J) hl

theorem rank_insertFactors_sub (hv : ∀ j ∉ Set.range e, v j ≠ 0)
    (D : Arr m K) (x y : Arr (fun i => m (e i)) K) (J : Finset κ) :
    (flat J ((insertFactors e v x-D) - (insertFactors e v y-D))).rank =
      (flat (restrictCut e J) (x-y)).rank := by
  rw [sub_sub_sub_cancel_right,← map_sub,rank_insertFactors e v hv]

theorem simple_iff (hv : ∀ j ∉ Set.range e, v j ≠ 0) (x : Arr (fun i => m (e i)) K) :
    IsSimple (insertFactors e v x) ↔ IsSimple x := by
  constructor
  · intro h I
    have t := h (I.image e)
    rwa [rank_insertFactors e v hv,restrictCut_image] at t
  · exact fun h J => (rank_insertFactors_le e v x J).trans (h _)

theorem center_iff (hv : ∀ j ∉ Set.range e, v j ≠ 0)
    (S : Set (Arr (fun i => m (e i)) K)) (D : Arr m K) (E : Arr (fun i => m (e i)) K) :
    IsCenter ((fun x => insertFactors e v x - D) '' S) (insertFactors e v E-D) ↔
      IsCenter S E := by
  constructor
  · intro h x hx
    have t := h _ (Set.mem_image_of_mem _ hx)
    rwa [sub_sub_sub_cancel_right,← map_sub,simple_iff e v hv] at t
  · rintro h _ ⟨x,hx,rfl⟩
    rw [sub_sub_sub_cancel_right,← map_sub,simple_iff e v hv]
    exact h x hx

theorem exists_center_iff (hv : ∀ j ∉ Set.range e, v j ≠ 0)
    (S : Set (Arr (fun i => m (e i)) K)) (D : Arr m K) :
    (∃ F, IsCenter ((fun x => insertFactors e v x - D) '' S) F) ↔
      ∃ E, IsCenter S E := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨L,h,hL⟩ := contraction e v hv
    refine ⟨L (D+F),fun x hx I => ?_⟩
    have t := (hL (insertFactors e v x - D - F) (I.image e)).trans
      (hF _ (Set.mem_image_of_mem _ hx) _)
    rwa [restrictCut_image,sub_sub,map_sub,h x] at t
  · rintro ⟨E,hE⟩
    exact ⟨_,(center_iff e v hv S D E).mpr hE⟩

theorem condition_iff (hv : ∀ j ∉ Set.range e, v j ≠ 0)
    (S : Set (Arr (fun i => m (e i)) K)) (D : Arr m K) :
    ConditionB ((fun x => insertFactors e v x - D) '' S) ↔ ConditionB S := by
  constructor
  · intro h x hx y hy I
    have t := h _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy) (I.image e)
    rwa [rank_insertFactors_sub e v hv,restrictCut_image] at t
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ J
    rw [rank_insertFactors_sub e v hv]
    exact h x hx y hy _

theorem detects_iff (hv : ∀ j ∉ Set.range e, v j ≠ 0)
    (S : Set (Arr (fun i => m (e i)) K)) (D : Arr m K) (J : Finset κ) :
    Detects ((fun x => insertFactors e v x - D) '' S) J ↔ Detects S (restrictCut e J) := by
  have he : (fun x => insertFactors e v x - D) '' S =
      (fun x => x - D) '' (insertFactors e v '' S) := by rw [Set.image_image]
  unfold Detects
  rw [he,diffSpan_translate,diffSpan_image]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,hr⟩
    exact ⟨x,hx,by rwa [rank_insertFactors e v hv] at hr⟩
  · rintro ⟨x,hx,hr⟩
    exact ⟨_,⟨x,hx,rfl⟩,by rwa [rank_insertFactors e v hv]⟩

/-- Permute the axes, embed the active factors, insert fixed factors and translate.
Both assertions about centers also hold for rectangular embeddings. -/
theorem transport {ν : Type} [Fintype ν] [DecidableEq ν] {n : ν → ℕ}
    (hv : ∀ j ∉ Set.range e, v j ≠ 0) (σ : ι ≃ ν)
    (A : (i : ι) → Matrix (Fin (m (e i))) (Fin (n (σ i))) K)
    (ha : ∀ i, Injective (A i).mulVec) (D : Arr m K) (S : Set (Arr n K)) :
    let F := fun x => insertFactors e v (axisMap σ A x) - D
    (∀ x y J, (flat J (F x - F y)).rank =
      (flat ((restrictCut e J).image σ) (x-y)).rank) ∧
    (ConditionB (F '' S) ↔ ConditionB S) ∧
    (∀ E, IsCenter (F '' S) (F E) ↔ IsCenter S E) ∧
    ((∃ H, IsCenter (F '' S) H) ↔ ∃ E, IsCenter S E) := by
  intro F
  have he : F '' S =
      (fun x => insertFactors e v x - D) '' ((fun x => axisMap σ A x - 0) '' S) := by
    rw [Set.image_image]
    simp only [sub_zero]
    rfl
  refine ⟨fun x y J => ?_,?_,fun E => ?_,?_⟩
  · unfold F
    rw [rank_insertFactors_sub e v hv,← map_sub,rank_axisMap_eq σ A ha]
  · rw [he,condition_iff e v hv,condition_axisMap_iff σ A ha]
  · rw [he]
    unfold F
    rw [center_iff e v hv]
    simpa only [sub_zero] using center_axisMap_iff σ A ha S 0 E
  · rw [he,exists_center_iff e v hv,exists_center_axisMap_iff σ A ha]

end IrreducibleTensorCenters.FixedInsertion
