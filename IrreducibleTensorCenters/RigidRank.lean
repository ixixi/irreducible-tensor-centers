module

public import IrreducibleTensorCenters.Active

/-! # Ignoring fixed factors in individual flattenings -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset


variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I J : Finset ι}
variable {x : Arr n K}

theorem rank_active (S : Set (Arr n K)) {x : Arr n K} (hx : x ∈ diffSpan K S) (J : Finset ι) :
    (flat J x).rank = (flat (J ∩ active S) x).rank := by
  let T : Set (Arr n K) := {x,0}
  have e (A : Finset ι) : cutSupport T A = mCols (flat A x) := by
    apply le_antisymm
    · apply cutSupport_le.mpr
      intro z hz b
      rw [diffSpan_eq_span_sub K (show (0 : Arr n K) ∈ T by simp [T])] at hz
      induction hz using span_induction with
      | mem z hz =>
        obtain ⟨u,hu,rfl⟩ := hz
        simp only [sub_zero]
        rcases (show u = x ∨ u = 0 from hu) with rfl|rfl
        · exact col_mem_mCols _ _
        · rw [map_zero];exact zero_mem _
      | zero => rw [map_zero];exact zero_mem _
      | add z w _ _ h g => rw [map_add];exact add_mem h g
      | smul a z _ h => rw [map_smul];exact smul_mem _ a h
    · have ht : x ∈ diffSpan K T := by
        simpa using sub_mem_diffSpan K (show x ∈ T by simp [T]) (show (0 : Arr n K) ∈ T by simp [T])
      exact mCols_le.mpr fun b => slice_support ht A b
  have hs : active T ⊆ active S := by
    intro i hi
    obtain ⟨_,t⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,t.trans (finrank_mono ?_)⟩
    rw [e]
    exact mCols_le.mpr fun b => slice_support hx _ b
  rw [← finrank_mCols,← finrank_mCols,← e,← e,cutSupport_active_eq T J,
      cutSupport_active_eq T (J ∩ active S),inter_assoc,inter_eq_right.mpr hs]

theorem rank_agree {A B : Finset ι} (hx : x ∈ diffSpan K S)
    (h : ∀ i ∈ active S, i ∈ A ↔ i ∈ B) : (flat A x).rank = (flat B x).rank := by
  have e : A ∩ active S = B ∩ active S := by
    ext i
    rw [mem_inter,mem_inter]
    exact ⟨fun u => ⟨(h i u.2).mp u.1,u.2⟩,fun u => ⟨(h i u.2).mpr u.1,u.2⟩⟩
  rw [rank_active S hx A,rank_active S hx B,e]

theorem rank_small_side (hx : x ∈ diffSpan K S) (a : ι) (ha : legDim S a = 2)
    (h : ∀ i ∈ active S, i ∈ J → i = a) : (flat J x).rank ≤ 2 := by
  apply (rank_le_of_colBlock (X := flat J x) (U := cutSupport S J) fun b => slice_support hx _ b).trans
  rw [cutSupport_active_eq]
  by_cases ht : a ∈ J ∩ active S
  · rw [show J ∩ active S = {a} by
          apply eq_singleton_iff_unique_mem.mpr
          exact ⟨ht,fun i hi => h i (mem_inter.mp hi).2 (mem_inter.mp hi).1⟩]
    exact ha.le
  rw [show J ∩ active S = ∅ by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact ht ((h i (mem_inter.mp hi).2 (mem_inter.mp hi).1) ▸ hi)]
  exact (cutSupport_empty_le S).trans (by decide)

end IrreducibleTensorCenters
