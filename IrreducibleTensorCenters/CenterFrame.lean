module

public import IrreducibleTensorCenters.CenterTriple

/-! # Three independent lines and three-point detection -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset

variable {ι K : Type} [Field K]

section Lines
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {U V' W : Submodule K V}

structure ThreeLines (U V' W : Submodule K V) : Prop where
  fst : finrank K U ≤ 1
  snd : finrank K V' ≤ 1
  thd : finrank K W ≤ 1
  dim : 3 ≤ finrank K ↥(U ⊔ V' ⊔ W)

namespace ThreeLines

omit [FiniteDimensional K V] in
theorem swap (h : ThreeLines U V' W) : ThreeLines V' U W :=
  ⟨h.snd,h.fst,h.thd,by rw [sup_comm V' U]; exact h.dim⟩

omit [FiniteDimensional K V] in
theorem rotate (h : ThreeLines U V' W) : ThreeLines V' W U :=
  ⟨h.snd,h.thd,h.fst,by rw [sup_comm _ U,← sup_assoc]; exact h.dim⟩

theorem full (h : ThreeLines U V' W) :
    finrank K ↥(U ⊔ V' ⊔ W) = 3 ∧ finrank K ↥(U ⊔ V') = 2 ∧
    Disjoint (U ⊔ V') W ∧ Disjoint U V' := by
  have a := finrank_sup_add_finrank_inf_eq U V'
  have b := finrank_sup_add_finrank_inf_eq (U ⊔ V') W
  have ⟨_,_,_,_⟩ := h
  refine ⟨by omega,by omega,disjoint_iff.mpr (finrank_eq_zero.mp ?_),
    disjoint_iff.mpr (finrank_eq_zero.mp ?_)⟩ <;> omega

theorem inter (h : ThreeLines U V' W) : (U ⊔ V') ⊓ (U ⊔ W) = U := by
  refine le_antisymm ?_ (le_inf le_sup_left le_sup_left)
  intro x hx
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp hx.2
  have t : w = 0 := Submodule.disjoint_def.mp h.full.2.2.1 _
    (by rw [show w = x-u by rw [← eq,add_sub_cancel_left]]
        exact sub_mem hx.1 ((le_sup_left : U ≤ U ⊔ V') hu)) hw
  rw [← eq,t,add_zero]
  exact hu

theorem meet_zero (h : ThreeLines U V' W) {X : Submodule K V}
    (a : X ≤ U ⊔ V') (b : X ≤ U ⊔ W) (c : X ≤ V' ⊔ W) : X = ⊥ := by
  have e : X ≤ U := (le_inf a b).trans h.inter.le
  rw [← disjoint_iff.mp h.rotate.full.2.2.1]
  exact le_antisymm (le_inf c e) ((disjoint_iff.mp h.rotate.full.2.2.1).le.trans bot_le)

end ThreeLines
end Lines

variable [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {S : Set (Arr n K)} {D x y z : Arr n K} {I : Finset ι}

theorem FreeThree.lines (h : FreeThree I x y z)
    (hx : IsSimple x) (hy : IsSimple y) (hz : IsSimple z) :
    ThreeLines (mCols (flat I x)) (mCols (flat I y)) (mCols (flat I z)) :=
  ⟨by rw [finrank_mCols]; exact hx _,by rw [finrank_mCols]; exact hy _,
    by rw [finrank_mCols]; exact hz _,h⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mCols_scale {m p : Type} (X : Matrix m p K) {t : K} (ht : t ≠ 0) :
    mCols (t • X) = mCols X := by
  have e (Z : Matrix m p K) (a : K) : mCols (a • Z) ≤ mCols Z :=
    mCols_le.mpr fun j => (mCols Z).smul_mem a (col_mem_mCols Z j)
  exact le_antisymm (e X t) (by simpa [inv_smul_smul₀ ht] using e (t • X) t⁻¹)

theorem pair_cols {t : K} (ht : t ≠ 0)
    (h : Disjoint (mCols (flat Iᶜ x)) (mCols (flat Iᶜ y))) :
    mCols (flat I (x - t • y)) = mCols (flat I x) ⊔ mCols (flat I y) := by
  have e (J) : mCols (flat J (t • y)) = mCols (flat J y) := mCols_scale _ ht
  rw [mCols_sub_eq_of_disjoint (T := Iᶜ) disjoint_compl_right (by rw [e]; exact h),e]

/-- A zero-sum combination written as two differences. -/
def triDiff (a : K) (x y z : Arr n K) := (x - y) - a • (z - y)

omit [Fintype ι] [DecidableEq ι] in
theorem triDiff_mem (a : K) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    triDiff a x y z ∈ diffSpan K S :=
  sub_mem (sub_mem_diffSpan K hx hy) ((diffSpan K S).smul_mem a (sub_mem_diffSpan K hz hy))

omit [Fintype ι] [DecidableEq ι] in
theorem triDiff_shift (a : K) (x y z D : Arr n K) :
    triDiff a x y z = (x-D - (1-a) • (y-D)) - a • (z-D) := by
  funext b
  simp only [triDiff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {a : K}

theorem triDiff_cols (ha : a ≠ 0) (hb : a ≠ 1)
    (h : ThreeLines (mCols (flat Iᶜ (x-D))) (mCols (flat Iᶜ (y-D))) (mCols (flat Iᶜ (z-D)))) :
    mCols (flat I (triDiff a x y z)) =
      mCols (flat I (x-D)) ⊔ mCols (flat I (y-D)) ⊔ mCols (flat I (z-D)) := by
  rw [triDiff_shift a x y z D]
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr hb.symm
  apply le_antisymm
  · have e := mCols_sub_le (flat I (x-D-(1-a) • (y-D))) (flat I (a • (z-D)))
    rw [pair_cols hn h.full.2.2.2,
      show mCols (flat I (a • (z-D))) = _ from mCols_scale (flat I (z-D)) ha] at e
    exact e
  · have hd : Disjoint (mCols (flat Iᶜ (x-D-(1-a) • (y-D)))) (mCols (flat Iᶜ (z-D))) := by
      apply Disjoint.mono_left _ h.full.2.2.1
      rw [flat_sub,show flat Iᶜ ((1-a) • (y-D)) = (1-a) • flat Iᶜ (y-D) from rfl]
      simpa only [mCols_scale _ hn] using mCols_sub_le (flat Iᶜ (x-D)) ((1-a) • flat Iᶜ (y-D))
    rw [pair_cols ha hd,pair_cols hn h.full.2.2.2]

theorem triDiff_upper (D : Arr n K) (ha : a ≠ 0) (hb : a ≠ 1) :
    (flat I (triDiff a x y z)).rank ≤
      finrank K ↥(mCols (flat I (x-D)) ⊔ mCols (flat I (y-D)) ⊔ mCols (flat I (z-D))) := by
  rw [← finrank_mCols,triDiff_shift a x y z D]
  apply finrank_mono
  have m1 := mCols_sub_le (flat I (x-D)) ((1-a) • flat I (y-D))
  have m2 := mCols_sub_le (flat I (x-D-(1-a) • (y-D))) (a • flat I (z-D))
  rw [mCols_scale _ (sub_ne_zero.mpr hb.symm)] at m1
  rw [mCols_scale _ ha] at m2
  exact m2.trans (sup_le_sup m1 le_rfl)

theorem three_point_detect (hd : IsCenter S D) (hi : Irred id S)
    (ha : a ≠ 0) (hb : a ≠ 1) :
    Generally tripleCoord (S ×ˢ S ×ˢ S) (fun p =>
      ∀ I, Wide S I → Wide S Iᶜ → (flat I (triDiff a p.1 p.2.1 p.2.2)).rank = 3) := by
  apply (generic_triple hd hi).imp
  intro p hp h J hJ hJ'
  have l := (h.2 J hJ).lines (hd _ hp.1) (hd _ hp.2.1) (hd _ hp.2.2)
  have r := (h.2 Jᶜ hJ').lines (hd _ hp.1) (hd _ hp.2.1) (hd _ hp.2.2)
  rw [← finrank_mCols,triDiff_cols ha hb r]
  exact l.full.1

theorem Irred.infinite_of_active (hi : Irred id S)
    (he : 1 ≤ (active S).card) : Infinite K := by
  apply not_finite_iff_infinite.mp
  intro f
  have t : diffSpan K S = ⊥ := by
    apply le_bot_iff.mp
    rw [diffSpan,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [hi.finite_points (Set.toFinite _) hx hy, sub_self]
    exact zero_mem _
  have e : active S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hii
    have g : cutSupport S {i} ≤ ⊥ := by
      rw [cutSupport_le,t]
      rintro z hz b
      rw [show z = 0 from hz,map_zero]
      exact zero_mem _
    have d : 2 ≤ finrank K (cutSupport S {i}) := (mem_filter.mp hii).2
    rw [le_bot_iff.mp g,finrank_bot] at d
    omega
  simp [e] at he

theorem center_highRank_of_wide (hi : Irred id S) (hd : IsCenter S D)
    (he : 1 ≤ (active S).card) (hw : Wide S I) (hu : Wide S Iᶜ) : HighRank S := by
  classical
  have := hi.infinite_of_active he
  obtain ⟨a,h⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have ⟨ha,hb⟩ : a ≠ 0 ∧ a ≠ 1 := by simpa using h
  obtain ⟨p,hp,h⟩ := (three_point_detect hd hi ha hb).witness
  exact ⟨I,_,triDiff_mem a hp.1 hp.2.1 hp.2.2,(h I hw hu).ge⟩

theorem center_iff_highRank (hi : Irred id S) (hB : ConditionB S)
    (he : 5 ≤ (active S).card) : (∃ D, IsCenter S D) ↔ HighRank S := by
  refine ⟨?_,fun h => (common_center hi hB h he).exists⟩
  rintro ⟨D,hD⟩
  obtain ⟨J,s,c⟩ := Finset.exists_subset_card_eq (s := active S) (n := 2) (by omega)
  have hw : Wide S J := Or.inl (by rw [inter_eq_left.mpr s,c])
  have hu : Wide S Jᶜ := by
    have t := active_card S J
    rw [inter_eq_left.mpr s,c] at t
    exact Or.inl (by omega)
  exact center_highRank_of_wide hi hD (by omega) hw hu

theorem center_iff_three_point (hi : Irred id S) (hB : ConditionB S)
    (he : 5 ≤ (active S).card) (hl : Wide S I) (hr : Wide S Iᶜ)
    (ha : a ≠ 0) (hb : a ≠ 1) :
    (∃ D, IsCenter S D) ↔ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, 3 ≤ (flat I (triDiff a x y z)).rank := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨p,hp,h⟩ := (three_point_detect hD hi ha hb).witness
    exact ⟨_,hp.1,_,hp.2.1,_,hp.2.2,(h I hl hr).ge⟩
  · rintro ⟨x,hx,y,hy,z,hz,h⟩
    exact (center_iff_highRank hi hB he).mpr ⟨I,_,triDiff_mem a hx hy hz,h⟩

def meeting (I : Finset ι) (x y z : Arr n K) : Submodule K (Arr n K) :=
  mCols (flat I (x-y)) ⊓ mCols (flat I (x-z))

/-- All attaining triples recover the very same center. The projection
is characterized columnwise by the two intersection subspaces. -/
theorem triple_recover (hd : IsCenter S D) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (ha : a ≠ 0) (hb : a ≠ 1) (h : 3 ≤ (flat I (triDiff a x y z)).rank) :
    (flat I (triDiff a x y z)).rank = 3 ∧
    meeting I x y z = mCols (flat I (x-D)) ∧
    meeting I y x z = mCols (flat I (y-D)) ∧
    ∀ j v, (v ∈ meeting I x y z ∧
      v - (flat I (x-y)).col j ∈ meeting I y x z) ↔
      v = (flat I x).col j - (flat I D).col j := by
  have l := (show FreeThree I (x-D) (y-D) (z-D) from
    h.trans (triDiff_upper D ha hb)).lines (hd _ hx) (hd _ hy) (hd _ hz)
  have h' : 3 ≤ (flat Iᶜ (triDiff a x y z)).rank := by rw [flat_compl,rank_transpose]; exact h
  have r := (show FreeThree Iᶜ (x-D) (y-D) (z-D) from
    h'.trans (triDiff_upper D ha hb)).lines (hd _ hx) (hd _ hy) (hd _ hz)
  have pair (u v : Arr n K) (d : Disjoint (mCols (flat Iᶜ (u-D))) (mCols (flat Iᶜ (v-D)))) :
      mCols (flat I (u-v)) = mCols (flat I (u-D)) ⊔ mCols (flat I (v-D)) := by
    rw [← sub_sub_sub_cancel_right u v D]
    exact mCols_sub_eq_of_disjoint disjoint_compl_right d
  have e : meeting I x y z = mCols (flat I (x-D)) := by
    rw [meeting,pair _ _ r.full.2.2.2,pair _ _ r.rotate.rotate.swap.full.2.2.2,l.inter]
  have f : meeting I y x z = mCols (flat I (y-D)) := by
    rw [meeting,pair _ _ r.swap.full.2.2.2,pair _ _ r.rotate.full.2.2.2,l.swap.inter]
  refine ⟨by rw [← finrank_mCols,triDiff_cols ha hb r,l.full.1],e,f,?_⟩
  intro j v
  rw [e,f]
  let u := (flat I (x-D)).col j
  have ok : u ∈ mCols (flat I (x-D)) ∧
      u - (flat I (x-y)).col j ∈ mCols (flat I (y-D)) := by
    refine ⟨col_mem_mCols _ _,?_⟩
    rw [show u - (flat I (x-y)).col j = (flat I (y-D)).col j by
      funext b; simp [u,Matrix.col]]
    exact col_mem_mCols _ j
  change _ ↔ v = u
  constructor
  · intro hv
    apply sub_eq_zero.mp
    exact Submodule.disjoint_def.mp l.full.2.2.2 _ (sub_mem hv.1 ok.1)
      (by simpa only [sub_sub_sub_cancel_right] using sub_mem hv.2 ok.2)
  · rintro rfl
    exact ok

end IrreducibleTensorCenters
