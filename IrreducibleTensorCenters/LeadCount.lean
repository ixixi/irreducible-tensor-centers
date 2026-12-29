module

public import IrreducibleTensorCenters.AffineLead

/-! Counting the leading words by triangular independence. -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Finset Module Submodule
variable {ι K : Type} {n : ι → ℕ} [Field K] [LinearOrder ι] [Fintype ι]

theorem card_leads (W : Submodule K (Arr n K)) :
    (leads W).card = finrank K W := by
  classical
  choose u hu hl using fun x : ↥(leads W) => mem_leads.mp x.property
  have hi : LinearIndependent K u := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    by_contra h
    let s := univ.filter (fun x => f x ≠ 0)
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image (fun x => wordWeight x.val)
      ⟨i,mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have eq := congrFun hf x.val
    rw [Finset.sum_apply, Finset.sum_eq_single x] at eq
    · exact mul_ne_zero (mem_filter.mp hx).2 (hl x).1 eq
    · intro y _ hy
      by_cases he : f y = 0
      · simp [he]
      have z : u y x.val = 0 := by
        by_contra hz
        apply hy
        exact Subtype.ext (wordWeight_injective (le_antisymm ((hl y).2 _ hz)
          (hmin y (mem_filter.mpr ⟨mem_univ _,he⟩))))
      simp [z]
    · simp
  refine le_antisymm ?_ (finrank_le_card_leads W)
  rw [← Fintype.card_coe, ← finrank_span_eq_card hi]
  exact finrank_mono (span_le.mpr (Set.range_subset_iff.mpr hu))

end IrreducibleTensorCenters
