module

public import IrreducibleTensorCenters.Exchange

/-! # Compatibility of a matrix center across cuts -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)}
variable {x y D : Arr n K} {I J T U : Finset ι}

theorem IsCenter.cut (hd : IsCenter S D) (I : Finset ι) : TensorCutCenter S I D :=
  fun x hx => hd x hx I

omit [Fintype ι] in
theorem cutSupport_le_of_shift {V : Submodule K (Arr n K)}
    (h : ∀ y ∈ S, mCols (flat I (y-D)) ≤ V) : cutSupport S I ≤ V := by
  apply matrixLeft_le
  apply diffSpan_le_of_shift (D := flat I D)
  rintro _ ⟨y,hy,rfl⟩
  exact mem_colBlock.mpr (h y hy)

omit [Fintype ι] in
theorem poly_flat_aug (I : Finset ι) (D x : Arr n K) :
    PolyMat id (fun y : Arr n K => (flat I x).fromCols (flat I (y-D))) := by
  rintro i (j|j)
  · exact .const _
  · exact (PolyFn.var (splice I i j)).sub (.const _)

theorem exists_independent (D : Arr n K) (hd : 2 ≤ finrank K (cutSupport S I)) (hx : x ≠ 0) :
    ∃ y ∈ S, 1 < ((flat I x).fromCols (flat I (y-D))).rank := by
  by_contra! h
  have hv : cutSupport S I ≤ mCols (flat I x) := by
    apply cutSupport_le_of_shift (D := D)
    intro y hy
    have t := h y hy
    rw [rank_fromCols] at t
    have e : mCols (flat I x) = mCols (flat I x) ⊔ mCols (flat I (y - D)) :=
      eq_of_le_of_finrank_le le_sup_left (by rw [finrank_mCols]; exact t.trans (rank_pos_flat I hx))
    exact le_sup_right.trans e.ge
  have hn : S.Nonempty := by
    by_contra hs
    have ht : cutSupport S I ≤ ⊥ :=
      cutSupport_le_of_shift (D := D) (fun z hz => (hs ⟨z,hz⟩).elim)
    rw [le_bot_iff.mp ht,finrank_bot] at hd
    omega
  obtain ⟨y,hy⟩ := hn
  have t := h y hy
  rw [rank_fromCols] at t
  exact (by decide : ¬ (2:ℕ) ≤ 1)
    ((hd.trans (finrank_mono (hv.trans le_sup_left))).trans t)

theorem independent_ne (hx : (flat I x).rank ≤ 1)
    (h : 1 < ((flat I x).fromCols (flat I y)).rank) : y ≠ 0 := by
  rintro rfl
  rw [rank_fromCols] at h
  have t : mCols (flat I (0 : Arr n K)) ≤ mCols (flat I x) := mCols_le.mpr (fun _ => zero_mem _)
  rw [sup_eq_left.mpr t,finrank_mCols] at h
  exact (not_lt_of_ge hx) h

/-- Separation on one block recovers the entire sum of column spaces
on any disjoint block. Neither a family nor a detecting cut is needed. -/
theorem mCols_sub_eq_of_disjoint (hjt : Disjoint J T)
    (hd : Disjoint (mCols (flat T x)) (mCols (flat T y))) :
    mCols (flat J (x - y)) = mCols (flat J x) ⊔ mCols (flat J y) := by
  have hd' := disjoint_cols_mono (show T ⊆ Jᶜ from fun i hi =>
    mem_compl.mpr (Finset.disjoint_right.mp hjt hi)) hd
  have r := rank_fromRows_le_sub_of_disjoint _ _ hd'
  rw [rank_fromRows,flat_compl,flat_compl,transpose_transpose,transpose_transpose,
    ← Matrix.transpose_sub,rank_transpose, ← flat_sub] at r
  refine eq_of_le_of_finrank_le ?_ (by rw [finrank_mCols]; exact r)
  rw [flat_sub]
  exact mCols_sub_le _ _

/-- If a block splits off every residual and its support has dimension
at least two, each residual belongs to the support on any disjoint block. -/
theorem split_residual_le_support (ht : TensorCutCenter S T D)
    (dt : 2 ≤ finrank K (cutSupport S T)) (hjt : Disjoint J T) (hx : x ∈ S) :
    mCols (flat J (x-D)) ≤ cutSupport S J := by
  by_cases ne : x-D = 0
  · rw [ne,mCols_le]
    exact fun _ => zero_mem _
  obtain ⟨y,hy,hy'⟩ := exists_independent D dt ne
  have eq := mCols_sub_eq_of_disjoint hjt (disjoint_cols_of_aug (ht _ hx) (ht _ hy) hy')
  rw [sub_sub_sub_cancel_right] at eq
  exact (le_sup_left.trans eq.ge).trans (mCols_le.mpr (fun b =>
    slice_support (sub_mem_diffSpan K hx hy) J b))

theorem augmented_bound (hb : ConditionB S) (ht : TensorCutCenter S T D)
    (hjt : Disjoint J T) (hx : x ∈ S) (hy : y ∈ S)
    (hind : 1 < ((flat T (x-D)).fromCols (flat T (y-D))).rank) :
    ((flat J (x-D)).fromCols (flat J (y-D))).rank ≤ 2 := by
  have eq := mCols_sub_eq_of_disjoint hjt (disjoint_cols_of_aug (ht _ hx) (ht _ hy) hind)
  rw [sub_sub_sub_cancel_right] at eq
  rw [rank_fromCols,← eq,finrank_mCols]
  exact hb _ hx _ hy J

/-- A residual direction of internal rank at least two fills the entire
internal support. -/
theorem support_filled (hi : Irred id S) (hb : ConditionB S) (ht : TensorCutCenter S T D)
    (dt : 2 ≤ finrank K (cutSupport S T)) (hjt : Disjoint J T)
    (hx : x ∈ S) (hr : 2 ≤ (flat J (x-D)).rank) :
    (flat J (x-D)).rank = 2 ∧ cutSupport S J ≤ mCols (flat J (x-D)) := by
  have ne : x-D ≠ 0 := by
    intro he
    rw [he,show flat J (0 : Arr n K) = 0 from rfl,rank_zero] at hr
    omega
  obtain ⟨y,hy,hy'⟩ := exists_independent D dt ne
  have aux : ∀ z ∈ S, ((flat J (x-D)).fromCols (flat J (z-D))).rank ≤ 2 := by
    apply Or.resolve_left (hi.rank_or (poly_flat_aug T D (x-D)) (poly_flat_aug J D (x-D))
        (k := 1) (l := 2) ?_) (fun h => not_lt_of_ge (h y hy) hy')
    intro z hz
    exact or_iff_not_imp_left.mpr (fun h => augmented_bound hb ht hjt hx hz (lt_of_not_ge h))
  have e (z) (hz : z ∈ S) : mCols (flat J (x-D)) =
      mCols (flat J (x-D)) ⊔ mCols (flat J (z-D)) := by
    apply eq_of_le_of_finrank_le le_sup_left
    rw [finrank_mCols, ← rank_fromCols]
    exact (aux _ hz).trans hr
  constructor
  · apply le_antisymm _ hr
    have a := aux y hy
    rw [rank_fromCols,← e y hy,finrank_mCols] at a
    exact a
  · exact cutSupport_le_of_shift (D := D) (fun z hz => le_sup_right.trans (e _ hz).ge)

theorem small_support (hi : Irred id S) (hb : ConditionB S) (ht : TensorCutCenter S T D)
    (dt : 2 ≤ finrank K (cutSupport S T)) (hjt : Disjoint J T)
    (hx : x ∈ S) (hr : 2 ≤ (flat J (x-D)).rank) :
    finrank K (cutSupport S J) ≤ 2 := by
  obtain ⟨e,t⟩ := support_filled hi hb ht dt hjt hx hr
  exact (finrank_mono t).trans ((finrank_mCols _).trans e).le

/-- A non-simple leg cannot lie outside two disjoint varying blocks
that split off from every residual. -/
theorem three_blocks (hi : Irred id S) (hb : ConditionB S)
    (ht : TensorCutCenter S T D) (hu : TensorCutCenter S U D)
    (dt : 2 ≤ finrank K (cutSupport S T)) (du : 2 ≤ finrank K (cutSupport S U))
    (d : Disjoint T U) (i : ι) (it : i ∉ T) (iu : i ∉ U) (hx : x ∈ S) :
    (flat {i} (x-D)).rank ≤ 1 := by
  by_contra! hr
  have ne : x-D ≠ 0 := by
    intro he
    rw [he,show flat {i} (0 : Arr n K) = 0 from rfl,rank_zero] at hr
    omega
  obtain ⟨y,hy,hty,huy⟩ := hi.rank_meet (poly_flat_aug T D (x-D)) (poly_flat_aug U D (x-D))
    (exists_independent D dt ne) (exists_independent D du ne)
  let J := insert i T
  have hj : 1 < (flat J (x-D)).rank := by
    by_contra! he
    have t := rank_one_sdiff (show T ⊆ J from subset_insert _ _) he (ht _ hx)
    have eq : J \ T = {i} := by ext a; by_cases h : a = i <;> simp [J,h,it]
    rw [eq] at t
    exact (not_le_of_gt hr) t
  have h₁ := disjoint_cols_mono (show T ⊆ J from subset_insert _ _)
    (disjoint_cols_of_aug (ht _ hx) (ht _ hy) hty)
  have h₂ := disjoint_cols_mono (show U ⊆ Jᶜ by
    intro j hj'
    apply mem_compl.mpr
    intro e
    exact (mem_insert.mp e).elim (fun h => iu (h ▸ hj')) (Finset.disjoint_right.mp d hj'))
    (disjoint_cols_of_aug (hu _ hx) (hu _ hy) huy)
  have h := rank_add_le_of_disjoint h₁ h₂
  rw [sub_sub_sub_cancel_right] at h
  have h₃ := h.trans (hb _ hx _ hy J)
  have h₄ := rank_pos_flat J (independent_ne (ht _ hx) hty)
  omega


/-- If a varying leg and its complement within a high-rank side are
both supported in dimension at least two, that leg must detect a
non-simple residual. -/
theorem witness_leg (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hn : ¬ IsCenter S D)
    {i : ι} (hi' : i ∈ I ∩ active S)
    (hk : 2 ≤ finrank K (cutSupport S (I.erase i))) :
    ∃ x ∈ S, 2 ≤ (flat {i} (x-D)).rank := by
  by_contra! ha
  have h₀ : TensorCutCenter S {i} D := fun x hx => Nat.le_of_lt_succ (ha x hx)
  have h₁ : TensorCutCenter S (I.erase i) D := by
    intro x hx
    rw [← sdiff_singleton_eq_erase]
    exact rank_one_sdiff (singleton_subset_iff.mpr (mem_inter.mp hi').1) (hc x hx) (h₀ x hx)
  have d₀ : 2 ≤ finrank K (cutSupport S {i}) := (mem_filter.mp (mem_inter.mp hi').2).2
  have d₂ : 2 ≤ finrank K (cutSupport S Iᶜ) := (by decide : (2:ℕ) ≤ 3).trans hd.compl.support
  apply hn
  intro x hx
  apply simple_of_legs
  intro j
  by_cases h : j = i
  · subst j; exact h₀ _ hx
  by_cases hj : j ∈ I
  · exact three_blocks hi hb h₀ hc.compl d₀ d₂
      (disjoint_singleton_left.mpr (by simpa using (mem_inter.mp hi').1))
      j (by simpa using h) (by simpa using hj) hx
  · exact three_blocks hi hb h₀ h₁ d₀ hk
      (disjoint_singleton_left.mpr (notMem_erase _ _)) j (by simpa using h)
      (fun e => hj (mem_erase.mp e).2) hx

theorem erase_nonsimple {i : ι} (hi : i ∈ I) (hc : (flat I x).rank ≤ 1)
    (hr : 2 ≤ (flat {i} x).rank) : 2 ≤ (flat (I.erase i) x).rank := by
  by_contra! h
  have t := rank_one_sdiff (erase_subset i I) hc (Nat.le_of_lt_succ h)
  have eq : I \ I.erase i = {i} := by ext j; by_cases e : j = i <;> simp [e,hi]
  rw [eq] at t
  omega

theorem centered_small_delete (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hn : ¬ IsCenter S D) : SmallDeletion S I := by
  intro i hi'
  by_cases hk : 2 ≤ finrank K (cutSupport S (I.erase i))
  · obtain ⟨x,hx,hr⟩ := witness_leg hi hb hd hc hn hi' hk
    have he := erase_nonsimple (mem_inter.mp hi').1 (hc _ hx) hr
    exact small_support hi hb hc.compl ((by decide : (2:ℕ) ≤ 3).trans hd.compl.support)
      (Disjoint.mono_left (erase_subset i I) disjoint_compl_right) hx he
  · omega

/-- Every internal residual slice belongs to the total support of the differences. -/
theorem residual_le_support (hd : Detects S I)
    (hc : TensorCutCenter S I D) (s : J ⊆ I) (hx : x ∈ S) :
    mCols (flat J (x-D)) ≤ cutSupport S J := by
  exact split_residual_le_support hc.compl
    ((by decide : (2:ℕ) ≤ 3).trans hd.compl.support)
    (Disjoint.mono_left s disjoint_compl_right) hx

theorem single_side_split (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hs : SingleSide S I) {i : ι} (h : i ∈ I)
    (hx : x ∈ S) : (flat {i} (x-D)).rank ≤ 1 := by
  obtain ⟨j,hj,_⟩ := hs
  by_cases e : i = j
  · subst j
    have he : (I.erase i) ∩ active S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨hki,hka⟩ := mem_inter.mp hk
      have e : k ∈ I ∩ active S := mem_inter.mpr ⟨(mem_erase.mp hki).2,hka⟩
      rw [hj,mem_singleton] at e
      exact (mem_erase.mp hki).1 e
    have le := finrank_mono (residual_le_support hd hc (J := I.erase i) (erase_subset _ _) hx)
    rw [finrank_mCols,cutSupport_active_eq,he] at le
    by_contra! hr
    exact (by decide : ¬ (2:ℕ) ≤ 1)
      (((erase_nonsimple h (hc _ hx) hr).trans le).trans (cutSupport_empty_le S))
  · have hn : i ∉ active S := fun hl => e (mem_singleton.mp (hj ▸ mem_inter.mpr ⟨h,hl⟩))
    have hu : legDim S i ≤ 1 := by simp [active] at hn;omega
    rw [← finrank_mCols]
    exact (finrank_mono (residual_le_support hd hc (singleton_subset_iff.mpr h) hx)).trans hu

theorem center_of_single_sides (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hl : SingleSide S I) (hr : SingleSide S Iᶜ) :
    IsCenter S D := by
  intro x hx
  apply simple_of_legs
  intro i
  by_cases h : i ∈ I
  · exact single_side_split hd hc hl h hx
  · exact single_side_split hd.compl hc.compl hr (mem_compl.mpr h) hx

end IrreducibleTensorCenters
