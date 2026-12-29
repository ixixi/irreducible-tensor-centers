module

public import IrreducibleTensorCenters.MatrixTraces

/-! # Internal cuts when the detecting cut has no center -/

@[expose] public section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {x y w : Arr n K} {I J : Finset ι} {i : ι}

omit [Fintype ι] in
theorem erase_flat_of_support (hi : i ∈ I) (hw : w ∈ cutSupport S I) :
    flat (I.erase i) w = (flat {i} w).transpose := by
  ext a b
  rw [flat_apply,transpose_apply,flat_apply]
  rw [← cutSupport_const hw (splice (I.erase i) a b) a,
      ← cutSupport_const hw (splice {i} b a) a]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [splice,hi]
  · by_cases hj : j ∈ I <;> simp [splice,h,hj]

omit [Fintype ι] in
theorem subcut_sup (hj : J ⊆ I)
    (he : mCols (flat I y) ⊔ mCols (flat I x) = cutSupport S I) :
    cutSupport S J ≤ mCols (flat J y) ⊔ mCols (flat J x) := by
  rw [support_subcut hj,← he]
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hz
  rw [mCols_le]
  intro j
  exact mem_sup.mpr ⟨_,slice_mem_cols hj ha j,_,slice_mem_cols hj hb j,rfl⟩

/-- For each plane of the family, two prescribed nonzero vectors can be avoided
by a second plane. Their intersection then gives another rank-one point. -/
theorem rank_one_point (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (h3 : finrank K (cutSupport S I) = 3)
    (hj : J ⊆ I) (hbig : 3 ≤ finrank K (cutSupport S J))
    (hx : x ∈ differences S) (hxi : (flat I x).rank = 2)
    {u v : Arr n K} (hu : u ∈ mCols (flat I x)) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    (flat J x).rank = 2 ∧
    ∃ w ∈ mCols (flat I x), w ≠ 0 ∧ u ∉ K ∙ w ∧ v ∉ K ∙ w ∧ (flat J w).rank = 1 := by
  obtain ⟨y,hy,hyi,hyu,hyv⟩ := avoid_two hi hb hd hu0 hv0
  obtain ⟨w,hw,hw',hw0⟩ := col_planes_meet h3 hx hy hxi hyi
  have he := subcut_intersection hb h3 hj hbig hx hy hyi (fun hh => hyu (hh hu)) hw hw' hw0
  have hle := (span_singleton_le_iff_mem _ _).mpr hw'
  exact ⟨he.1,w,hw,hw0,fun h => hyu (hle h),fun h => hyv (hle h),he.2⟩

theorem one_leg_of_plane (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (h3 : finrank K (cutSupport S I) = 3) (hiI : i ∈ I)
    (hbig : 3 ≤ finrank K (cutSupport S (I.erase i)))
    (hx : x ∈ differences S) (hxi : (flat I x).rank = 2) :
    (flat {i} x).rank ≤ 1 := by
  have hf := (finrank_mCols _).trans hxi
  have aux {u v : Arr n K} := rank_one_point hi hb hd h3 (Finset.erase_subset i I) hbig hx hxi (u := u) (v := v)
  rcases three_points_one_side hf (flatMap (I.erase i))
    (fun _ hu hn _ _ hn' => (aux hu hn hn').2) with ⟨U,hU,h⟩|⟨V,hV,h⟩
  · obtain ⟨u,hu,hn⟩ := exists_mem_ne_zero_of_ne_bot
      (one_le_finrank_iff.mp (show 1 ≤ finrank K (mCols (flat I x)) by omega))
    have hr := (aux hu hn hn).1
    have hm := finrank_mono ((cols_subcut (Finset.erase_subset i I)).mpr h)
    rw [finrank_mCols,hr] at hm
    omega
  · have hm : mCols (flat {i} x) ≤ V := by
      rw [cols_subcut (Finset.singleton_subset_iff.mpr hiI)]
      intro u hu
      have he : mCols (flat (I.erase i) u).transpose ≤ V := h u hu
      rw [erase_flat_of_support hiI (diff_cols_le hx I hu),transpose_transpose] at he
      exact he
    rw [← finrank_mCols]
    exact (finrank_mono hm).trans hV

/-- A noncentered detecting cut admits no deletion of an active factor that
leaves a support of dimension three or more. -/
theorem noCenter_small_delete (hi : Irred id S) (hB : ConditionB S) (hd : Detects S I)
    (hn : ¬ ∃ D, ∀ X ∈ flat I '' S, (X-D).rank ≤ 1) :
    ∀ i ∈ I ∩ active S, finrank K (cutSupport S (I.erase i)) ≤ 2 := by
  intro i hi'
  obtain ⟨hiI,hiA⟩ := Finset.mem_inter.mp hi'
  have hact : 2 ≤ finrank K (cutSupport S {i}) := (Finset.mem_filter.mp hiA).2
  have h3 : finrank K (cutSupport S I) = 3 :=
    ((matrixCenter_or_small (matrixIrred_flat hi I) (hB.flat_image I) hd.image).resolve_left hn).1
  by_contra! hbig
  obtain ⟨u,_,hu⟩ := exists_mem_ne_zero_of_ne_bot
    (one_le_finrank_iff.mp (show 1 ≤ finrank K (cutSupport S I) by omega))
  obtain ⟨x,hx,hxi,_⟩ := avoid_two hi hB hd hu hu
  have hx2 := (finrank_mCols _).trans hxi
  obtain ⟨v,hv,hv0⟩ := exists_mem_ne_zero_of_ne_bot
    (one_le_finrank_iff.mp (show 1 ≤ finrank K (mCols (flat I x)) by omega))
  obtain ⟨y,hy,hyi,hyv,_⟩ := avoid_two hi hB hd hv0 hv0
  have he := fill_by_outside (diff_cols_le hy I) (diff_cols_le hx I)
    ((finrank_mCols _).trans hyi) h3.le (fun h => hyv (h hv))
  have hs := subcut_sup (Finset.singleton_subset_iff.mpr hiI) he
  have h1 := hact.trans (finrank_mono hs)
  have hx1 := one_leg_of_plane hi hB hd h3 hiI hbig hx hxi
  have hy1 := one_leg_of_plane hi hB hd h3 hiI hbig hy hyi
  have hdj := disjoint_cols_of_aug hy1 hx1 (by rw [rank_fromCols]; exact h1)
  obtain ⟨w,hw,hw',hw0⟩ := col_planes_meet h3 hx hy hxi hyi
  exact hw0 (Submodule.disjoint_def.mp
    (disjoint_cols_mono (Finset.singleton_subset_iff.mpr hiI) hdj) w hw' hw)

end IrreducibleTensorCenters
end
