module

public import IrreducibleTensorCenters.Active

/-! # Exchange identities, restriction and disjointness -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)}
variable {x y : Arr n K} {I J : Finset ι}

theorem rank_one_iff_exchange :
    (flat I x).rank ≤ 1 ↔ ∀ a b, x a * x b = x (splice I a b) * x (splice I b a) := by
  rw [rank_le_iff_minors]
  constructor
  · intro h a b
    have t := h ![a,b] ![a,b]
    rw [det_fin_two] at t
    simpa [sub_eq_zero] using t
  · intro h a b
    rw [det_fin_two,sub_eq_zero]
    simp only [submatrix_apply,flat_apply]
    rw [h (splice I (a 0) (b 0)) (splice I (a 1) (b 1))]
    have eq (r s t u : Word n) : splice I (splice I r s) (splice I t u) = splice I r u := by
      funext i
      by_cases hi : i ∈ I <;> simp [splice,hi]
    rw [eq,eq]

theorem rank_one_sdiff (s : J ⊆ I) (hi : (flat I x).rank ≤ 1) (hj : (flat J x).rank ≤ 1) :
    (flat (I \ J) x).rank ≤ 1 := by
  rw [rank_one_iff_exchange] at *
  intro a b
  have e (a b : Word n) : splice J (splice I b a) (splice I a b) = splice (I \ J) a b := by
    funext i
    by_cases t : i ∈ J
    · simp [splice,t,s t]
    · simp [splice,t]
  rw [hi,hj (splice I a b),e,e,mul_comm]

theorem rank_one_union (d : Disjoint I J) (hi : (flat I x).rank ≤ 1) (hj : (flat J x).rank ≤ 1) :
    (flat (I ∪ J) x).rank ≤ 1 := by
  rw [rank_one_iff_exchange] at *
  intro a b
  have e (a b : Word n) : splice J (splice I b a) (splice I a b) = splice (I ∪ J) a b := by
    funext i
    by_cases t : i ∈ J
    · simp [splice,t,Finset.disjoint_right.mp d t]
    · simp [splice,t]
  rw [hi,hj (splice I a b),e,e,mul_comm]

theorem simple_of_legs (h : ∀ i, (flat {i} x).rank ≤ 1) : IsSimple x := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    apply rank_one_iff_exchange.mpr
    have e (a b : Word n) : splice ∅ a b = b := by funext i; simp [splice]
    exact fun a b => by rw [e,e,mul_comm]
  | @insert i I hi ih =>
    rw [← singleton_union]
    exact rank_one_union (disjoint_singleton_left.mpr hi) (h i) ih

omit [Fintype ι] in
theorem slice_mem_cols (s : J ⊆ I) {u : Arr n K} (h : u ∈ mCols (flat I x)) (b : Word n) :
    slice J b u ∈ mCols (flat J x) := by
  suffices mCols (flat I x) ≤ (mCols (flat J x)).comap (slice J b) from this h
  rw [mCols_le]
  intro c
  change slice J b (slice I c x) ∈ mCols (flat J x)
  rw [slice_slice s]
  exact col_mem_mCols _ _

omit [Fintype ι] in
theorem disjoint_cols_mono (s : J ⊆ I)
    (h : Disjoint (mCols (flat J x)) (mCols (flat J y))) :
    Disjoint (mCols (flat I x)) (mCols (flat I y)) := by
  rw [Submodule.disjoint_def] at *
  intro u hx hy
  funext b
  have t := h _ (slice_mem_cols s hx b) (slice_mem_cols s hy b)
  simpa only [slice_apply,splice_self] using congrFun t b

theorem rank_pos_flat (I : Finset ι) (h : x ≠ 0) : 1 ≤ (flat I x).rank :=
  rank_pos_of_ne_zero fun e => h (flat_injective I (show flat I x = flat I 0 from e))

theorem disjoint_cols_of_aug (hx : (flat I x).rank ≤ 1) (hy : (flat I y).rank ≤ 1)
    (h : 1 < ((flat I x).fromCols (flat I y)).rank) :
    Disjoint (mCols (flat I x)) (mCols (flat I y)) := by
  rw [rank_fromCols] at h
  have t := finrank_sup_add_finrank_inf_eq (mCols (flat I x)) (mCols (flat I y))
  rw [finrank_mCols,finrank_mCols] at t
  apply disjoint_iff.mpr
  apply finrank_eq_zero.mp
  omega

theorem rank_add_le_of_disjoint (hc : Disjoint (mCols (flat I x)) (mCols (flat I y)))
    (hr : Disjoint (mCols (flat Iᶜ x)) (mCols (flat Iᶜ y))) :
    (flat I x).rank + (flat I y).rank ≤ (flat I (x-y)).rank := by
  have t := rank_fromRows_le_sub_of_disjoint _ _ hc
  rw [rank_fromRows] at t
  rw [flat_compl,flat_compl] at hr
  have d := finrank_sup_add_finrank_inf_eq (mCols (flat I x).transpose) (mCols (flat I y).transpose)
  rw [disjoint_iff.mp hr,finrank_bot,add_zero,finrank_mCols,finrank_mCols,
    Matrix.rank_transpose,Matrix.rank_transpose] at d
  exact d.ge.trans t

def TensorCutCenter (S : Set (Arr n K)) (I : Finset ι) (D : Arr n K) : Prop :=
  ∀ x ∈ S, (flat I (x - D)).rank ≤ 1

/-- Recover a tensor center by restricting the redundant rows and columns. -/
theorem cutCenter_iff (I : Finset ι) (S : Set (Arr n K)) :
    (∃ D, ∀ X ∈ flat I '' S, (X-D).rank ≤ 1) ↔ ∃ D, TensorCutCenter S I D := by
  constructor
  · rintro ⟨M,hM⟩
    by_cases h : Nonempty (Word n)
    · obtain ⟨a⟩ := h
      let r (b : Word n) := splice I b a
      let c (b : Word n) := splice I a b
      refine ⟨fun b => M (r b) (c b), fun x hx => ?_⟩
      have e : flat I (x - fun b => M (r b) (c b)) = (flat I x - M).submatrix r c := by
        ext u v
        have er : r (splice I u v) = r u := by
          funext i; by_cases hi : i ∈ I <;> simp [r,splice,hi]
        have ec : c (splice I u v) = c v := by
          funext i; by_cases hi : i ∈ I <;> simp [c,splice,hi]
        have es : splice I (r u) (c v) = splice I u v := by
          funext i; by_cases hi : i ∈ I <;> simp [r,c,splice,hi]
        simp only [submatrix_apply,Matrix.sub_apply,flat_apply,Pi.sub_apply,er,ec,es]
      rw [e]
      exact (rank_submatrix_le _ _ _).trans (hM _ ⟨x,hx,rfl⟩)
    · exact ⟨0, fun _ _ => rank_one_iff_exchange.mpr (fun a => (h ⟨a⟩).elim)⟩
  · rintro ⟨D,hD⟩
    refine ⟨flat I D, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hD x hx

theorem TensorCutCenter.compl {D : Arr n K} (h : TensorCutCenter S I D) :
    TensorCutCenter S Iᶜ D := by
  intro x hx
  rw [flat_compl,rank_transpose]
  exact h _ hx

end IrreducibleTensorCenters
