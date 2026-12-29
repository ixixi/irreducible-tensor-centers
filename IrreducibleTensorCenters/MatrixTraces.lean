module

public import IrreducibleTensorCenters.MatrixNoLine
public import IrreducibleTensorCenters.Centered

/-! # Intersections of the two-dimensional column spaces of the differences -/

@[expose] public section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

section General

variable {K V m n : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Adding any vector outside a plane fills a containing three-space. -/
theorem fill_by_outside {U W T : Submodule K V}
    (hu : U ≤ T) (hw : W ≤ T) {d : ℕ} (h1 : finrank K U = d)
    (h2 : finrank K T ≤ d + 1) (h : ¬ W ≤ U) : U ⊔ W = T := by
  have he : U < U ⊔ W :=
    lt_of_le_not_ge le_sup_left fun hh => h (le_sup_right.trans hh)
  have := finrank_lt_finrank_of_lt he
  exact eq_of_le_of_finrank_le (sup_le hu hw) (by omega)

theorem planeBasis {H : Submodule K V} (hd : finrank K H = 2)
    {u v : V} (hu : u ∈ H) (hn : u ≠ 0) (hv : v ∈ H) (hc : v ∉ K ∙ u) :
    K ∙ u ⊔ K ∙ v = H := by
  apply fill_by_outside ((span_singleton_le_iff_mem _ _).mpr hu)
    ((span_singleton_le_iff_mem _ _).mpr hv) (finrank_span_singleton hn) hd.le
  exact fun h => hc ((span_singleton_le_iff_mem _ _).mp h)

variable [Fintype m] [Fintype n]

/-- Three distinct rank-one points on a projective line suffice. -/
theorem three_points_one_side {H : Submodule K V} (hd : finrank K H = 2)
    (F : V →ₗ[K] Matrix m n K)
    (h : ∀ u ∈ H, u ≠ 0 → ∀ v ∈ H, v ≠ 0 →
      ∃ w ∈ H, w ≠ 0 ∧ u ∉ K ∙ w ∧ v ∉ K ∙ w ∧ (F w).rank = 1) :
    (∃ U : Submodule K (m → K), finrank K U ≤ 1 ∧ ∀ w ∈ H, mCols (F w) ≤ U) ∨
    (∃ U : Submodule K (n → K), finrank K U ≤ 1 ∧ ∀ w ∈ H, mCols (F w).transpose ≤ U) := by
  obtain ⟨e,he,en⟩ := exists_mem_ne_zero_of_ne_bot
    (one_le_finrank_iff.mp (show 1 ≤ finrank K H by omega))
  obtain ⟨u,hu,un,_,_,ru⟩ := h e he en e he en
  obtain ⟨v,hv,vn,uv,_,rv⟩ := h u hu un u hu un
  obtain ⟨w,hw,wn,uw,vw,rw'⟩ := h u hu un v hv vn
  have huv := planeBasis hd hv vn hu uv
  have huw := planeBasis hd hw wn hu uw
  have hw' := huv.ge hw
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_sup.mp hw'
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
  have hb : b ≠ 0 := by
    intro hh
    rw [hh,zero_smul,add_zero] at hxy
    have ha : a ≠ 0 := by
      intro ha
      rw [ha,zero_smul] at hxy
      exact wn hxy.symm
    exact vw (mem_span_singleton.mpr ⟨a⁻¹,by rw [← hxy, inv_smul_smul₀ ha]⟩)
  have r1 : (F (b • u)).rank ≤ 1 := by
    rw [map_smul,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hb),ru]
  have r2 : (F (b • u) - F w).rank ≤ 1 := by
    rw [← map_sub,← hxy,sub_add_cancel_right,← neg_smul,map_smul]
    by_cases ha : a = 0
    · simp [ha]
    · rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr (neg_ne_zero.mpr ha)),rv]
  have inherit (W : Submodule K (Matrix m n K)) (h1 : F w ∈ W) (h2 : F (b • u) ∈ W) :
      ∀ z ∈ H, F z ∈ W := by
    have hle : H ≤ W.comap F := by
      rw [← huw]
      refine sup_le ((span_singleton_le_iff_mem _ _).mpr h1) ?_
      exact (span_singleton_le_iff_mem _ _).mpr ((W.comap F).smul_mem_iff hb |>.mp h2)
    exact fun _ hz => hle hz
  rcases parallel_of_rank_one rw' r1 r2 with hl|hr
  · left
    exact ⟨mCols (F w),by rw [finrank_mCols,rw'],fun z hz =>
      mem_colBlock.mp (inherit _ (mem_colBlock.mpr le_rfl) (mem_colBlock.mpr hl) z hz)⟩
  · right
    exact ⟨mCols (F w).transpose,by rw [finrank_mCols,rank_transpose,rw'],fun z hz =>
      mem_rowBlock.mp (inherit _ (mem_rowBlock.mpr le_rfl) (mem_rowBlock.mpr hr) z hz)⟩

end General

section Cuts

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)}
variable {x y u : Arr n K} {I J : Finset ι}

omit [Fintype ι] in
theorem cols_subcut (hj : J ⊆ I) {U : Submodule K (Arr n K)} :
    mCols (flat J x) ≤ U ↔ ∀ u ∈ mCols (flat I x), mCols (flat J u) ≤ U := by
  refine ⟨fun h u hu => mCols_le.mpr (fun b => h (slice_mem_cols hj hu b)), fun h => ?_⟩
  apply mCols_le.mpr
  intro b
  have hh : slice J b (slice I b x) ∈ U :=
    h _ (col_mem_mCols (flat I x) b) (col_mem_mCols _ b)
  rw [slice_slice hj,splice_self] at hh
  exact hh

omit [Fintype ι] in
theorem support_subcut (hj : J ⊆ I) {U : Submodule K (Arr n K)} :
    cutSupport S J ≤ U ↔ ∀ u ∈ cutSupport S I, mCols (flat J u) ≤ U := by
  refine ⟨fun h u hu => mCols_le.mpr (fun b => h (slice_mem_cutSupport hj hu b)), fun h => ?_⟩
  rw [cutSupport_le]
  intro z hz b
  have hh : slice J b (slice I b z) ∈ U :=
    h _ (slice_support hz _ _) (col_mem_mCols _ b)
  rw [slice_slice hj,splice_self] at hh
  exact hh

omit [Fintype ι] in
theorem diff_cols_le (hz : x ∈ differences S) (I : Finset ι) :
    mCols (flat I x) ≤ cutSupport S I :=
  mCols_le.mpr fun b => slice_support (Submodule.subset_span hz) I b

theorem difference_rank (hb : ConditionB S) (hz : x ∈ differences S) (I : Finset ι) :
    (flat I x).rank ≤ 2 := by
  obtain ⟨a,ha,b,hb',rfl⟩ := hz
  exact hb a ha b hb' I

theorem avoid_two (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    {u v : Arr n K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ y ∈ differences S, (flat I y).rank = 2 ∧ u ∉ mCols (flat I y) ∧ v ∉ mCols (flat I y) := by
  have test (a : Arr n K) (ha : a ≠ 0) {z : Arr n K} (hz : z ∈ differences S) :
      2 < (augment a (flat I z)).rank ↔
      (flat I z).rank = 2 ∧ a ∉ mCols (flat I z) := by
    rw [← finrank_mCols,mCols_augment]
    have h2 := difference_rank hb hz I
    constructor
    · intro h
      have hdim := finrank_sup_add_finrank_inf_eq (mCols (flat I z)) (K ∙ a)
      rw [finrank_mCols,finrank_span_singleton ha] at hdim
      refine ⟨by omega,fun hm => ?_⟩
      rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hm), finrank_mCols] at h
      omega
    · rintro ⟨hr,hn⟩
      have hh : mCols (flat I z) < mCols (flat I z) ⊔ K ∙ a := lt_of_le_not_ge
        le_sup_left fun h => hn (h (Submodule.mem_sup_right (mem_span_singleton_self _)))
      simpa only [finrank_mCols,hr] using finrank_lt_finrank_of_lt hh
  have he (a : Arr n K) (ha : a ≠ 0) :
      ∃ z ∈ differences S, 2 < (augment a (flat I z)).rank := by
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hr,hn⟩ :=
      exists_rank_two_avoiding (hi.nonempty.image _) (hb.flat_image I) hd.image ha
    have hz : x-y ∈ differences S := ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,hz,(test a ha hz).mpr ⟨hr,hn⟩⟩
  have hp : PolyMat id (flat I : Arr n K → _) := fun i j => .var (splice I i j)
  obtain ⟨y,hy,h1,h2⟩ := hi.differences_image.rank_meet
    (hp.augment u) (hp.augment v) (he _ hu) (he _ hv)
  exact ⟨y,hy,((test u hu hy).mp h1).1,((test u hu hy).mp h1).2,((test v hv hy).mp h2).2⟩

theorem col_planes_meet (h3 : finrank K (cutSupport S I) = 3)
    (hx : x ∈ differences S) (hy : y ∈ differences S)
    (hxi : (flat I x).rank = 2) (hyi : (flat I y).rank = 2) :
    ∃ w ∈ mCols (flat I x), w ∈ mCols (flat I y) ∧ w ≠ 0 := by
  have h := meet_plane_pos (U := mCols (flat I x)) (V' := mCols (flat I y))
    ((finrank_mCols (flat I x)).trans hxi) ((finrank_mCols (flat I y)).trans hyi)
    ((finrank_mono (sup_le (diff_cols_le hx I) (diff_cols_le hy I))).trans h3.le)
  obtain ⟨w,⟨h1,h2⟩,hn⟩ := exists_mem_ne_zero_of_ne_bot (one_le_finrank_iff.mp h)
  exact ⟨w,h1,h2,hn⟩

theorem subcut_intersection (hb : ConditionB S) (h3 : finrank K (cutSupport S I) = 3)
    (hj : J ⊆ I) (hbig : 3 ≤ finrank K (cutSupport S J))
    (hx : x ∈ differences S) (hy : y ∈ differences S)
    (hyi : (flat I y).rank = 2) (hn : ¬ mCols (flat I x) ≤ mCols (flat I y))
    {w : Arr n K} (hw : w ∈ mCols (flat I x)) (hw' : w ∈ mCols (flat I y)) (hw0 : w ≠ 0) :
    (flat J x).rank = 2 ∧ (flat J w).rank = 1 := by
  have he := fill_by_outside (diff_cols_le hy I) (diff_cols_le hx I)
    ((finrank_mCols _).trans hyi) h3.le hn
  have hsup : cutSupport S J ≤ mCols (flat J y) ⊔ mCols (flat J x) := by
    rw [support_subcut hj,← he]
    intro z hz
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_sup.mp hz
    rw [mCols_le]
    intro j
    exact mem_sup.mpr ⟨_,slice_mem_cols hj ha j,_,slice_mem_cols hj hb' j,rfl⟩
  have hinf : mCols (flat J w) ≤ mCols (flat J y) ⊓ mCols (flat J x) :=
    le_inf ((cols_subcut hj).mp le_rfl w hw') ((cols_subcut hj).mp le_rfl w hw)
  have h1 := hbig.trans (finrank_mono hsup)
  have h2 := finrank_mono hinf
  rw [finrank_mCols] at h2
  have h0 := rank_pos_flat J hw0
  have hf := finrank_sup_add_finrank_inf_eq (mCols (flat J y)) (mCols (flat J x))
  rw [finrank_mCols,finrank_mCols] at hf
  have hx' := difference_rank hb hx J
  have hy' := difference_rank hb hy J
  have hle := (Nat.add_le_add h1 h2).trans hf.le
  omega

end Cuts

end IrreducibleTensorCenters
end
