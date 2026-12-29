module

public import IrreducibleTensorCenters.DimensionHigh
public import IrreducibleTensorCenters.LowExamples
public import IrreducibleTensorCenters.Preliminaries

/-! # The two algebraic dimension maxima and their equality cases -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Finset
open scoped ENat

variable {ι K : Type} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {S : Set (Arr n K)} {D : Arr n K}

theorem dim_cone_shift (hn : ∀ i, 2 ≤ n i) (D : Arr n K) :
    familyDim id {x | IsSimple (x-D)} = ((1 + ∑ i, (n i - 1) : ℕ) : WithBot ℕ∞) := by
  have e : (fun x => x - (-D)) '' Cone n K = {x | IsSimple (x-D)} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [Cone] using hy
    · intro hx; exact ⟨x-D,hx,by simp⟩
  rw [← e, (Cone.irred K n).dim_sub, Cone.familyDim_eq K n hn]

theorem dim_centered_eq (hn : ∀ i, 2 ≤ n i) (hc : IsCenter S D) :
    familyDim id S = (lowCap n : ℕ) ↔
      (1 + ∑ i, (n i - 1)) = lowCap n ∧ zClosure S = {x | IsSimple (x-D)} := by
  have hs : S ⊆ {x | IsSimple (x-D)} := fun _ hx => hc _ hx
  constructor
  · intro h
    have eq : (1 + ∑ i, (n i - 1)) = lowCap n := by
      apply le_antisymm (le_max_left _ _)
      have t := familyDim_mono id hs
      rw [h, dim_cone_shift hn] at t
      exact_mod_cast t
    refine ⟨eq,Set.Subset.antisymm (fun _ hx => closure_center.mpr hc _ hx) ?_⟩
    have hi : Irred id {x | IsSimple (x-D)} := by
      have he := (Cone.irred K n).translate (-D)
      rw [show (fun x => x - (-D)) '' Cone n K = {x | IsSimple (x-D)} by
        ext x; constructor
        · rintro ⟨y,hy,rfl⟩; simpa [Cone] using hy
        · intro hx; exact ⟨x-D,hx,by simp⟩] at he
      exact he
    exact hi.dim_dense hs (dim_cone_shift hn _) (by rw [h,eq])
  · rintro ⟨eq,e⟩
    rw [← familyDim_closure S,e,dim_cone_shift hn,eq]

theorem dim_all (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (hi : Irred id S) (hb : ConditionB S) : familyDim id S ≤ (lowCap n : ℕ) := by
  by_cases hc : ∃ D, IsCenter S D
  · obtain ⟨D,hD⟩ := hc
    have h := familyDim_mono id (show S ⊆ {x | IsSimple (x-D)} from fun _ hx => hD _ hx)
    rw [dim_cone_shift hn] at h
    exact h.trans (by exact_mod_cast (show 1 + ∑ i, (n i - 1) ≤ lowCap n from le_max_left _ _))
  by_cases hh : HighRank S
  · exact (dim_high hi hb hh hc).le.trans (by
      exact_mod_cast (show max (2 * univ.sup n) 8 ≤ lowCap n from le_max_right _ _))
  have hl : LowRank (diffSpan K S) := of_not_not (highRank_iff.not.mp hh)
  exact (dim_affine_le hi.nonempty).trans (by exact_mod_cast lowRank_sharp hd hn _ hl)

theorem dim_noncentered_eq (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (hc : Candidate S) :
    familyDim id S = (lowCap n : ℕ) ↔
      finrank K (diffSpan K S) = lowCap n ∧ LowRank (diffSpan K S) ∧
      ∀ a ∈ S, zClosure S = {x | x-a ∈ diffSpan K S} := by
  constructor
  · intro h
    have hl : LowRank (diffSpan K S) := by
      by_contra bad
      have t := dim_high hc.1 hc.2.1 (highRank_iff.mpr bad) hc.2.2
      rw [h] at t
      exact (not_lt_of_ge (show max (2 * univ.sup n) 8 ≤ lowCap n from le_max_right _ _))
        (by exact_mod_cast t)
    have eq := le_antisymm (lowRank_sharp hd hn _ hl) (by
      have lt := dim_affine_le hc.1.nonempty
      rw [h] at lt
      exact_mod_cast lt)
    exact ⟨eq,hl,fun _ ha => dim_affine_eq ha (by rw [eq,h])⟩
  · rintro ⟨eq,_,e⟩
    obtain ⟨a,ha⟩ := hc.1.nonempty
    rw [← familyDim_closure S, e a ha, familyDim_affine, eq]

theorem dimension_maxima (K : Type) [Field K] [Infinite K]
    (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) :
    IsGreatest {r | ∃ S : Set (Arr n K), Candidate S ∧ familyDim id S = r} (lowCap n : ℕ) ∧
    IsGreatest {r | ∃ S : Set (Arr n K), Irred id S ∧ ConditionB S ∧ familyDim id S = r}
      (lowCap n : ℕ) := by
  obtain ⟨W,hc,hw⟩ := lowRank_attained K hd hn
  have he : familyDim id (↑W : Set (Arr n K)) = (lowCap n : ℕ) := by
    rw [familyDim_submodule,hw]
  refine ⟨⟨⟨_,hc,he⟩,?_⟩,⟨⟨_,hc.1,hc.2.1,he⟩,?_⟩⟩
  · rintro _ ⟨S,hc,rfl⟩
    exact dim_all hd hn hc.1 hc.2.1
  · rintro _ ⟨S,hi,hb,rfl⟩
    exact dim_all hd hn hi hb

theorem dim_centered_attained (K : Type) [Field K] [Infinite K] (hn : ∀ i, 2 ≤ n i)
    (h : 1 + ∑ i, (n i - 1) = lowCap n) :
    Irred id (Cone n K) ∧ ConditionB (Cone n K) ∧ IsCenter (Cone n K) 0 ∧
      familyDim id (Cone n K) = (lowCap n : ℕ) := by
  have hc : IsCenter (Cone n K) 0 := by intro x hx; rwa [sub_zero]
  exact ⟨Cone.irred K n,hc.condition,hc,by rw [Cone.familyDim_eq K n hn,h]⟩

end IrreducibleTensorCenters
