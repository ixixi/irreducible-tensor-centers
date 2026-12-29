module

public import IrreducibleTensorCenters.Extremal
public import IrreducibleTensorCenters.ExtremalProduct
public import IrreducibleTensorCenters.AffineBlock

/-! # Realizing distinct extremizers when two terms tie -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Finset
variable {ι K : Type} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

omit [DecidableEq ι] in
theorem binary_extremal_cases (hd : 3 ≤ Fintype.card ι) (hb : ∀ i, n i = 2) :
    4 * univ.sup n = 8 ∧ (1 + ∑ i, (n i - 1)) = Fintype.card ι + 1 ∧
    ((Fintype.card ι = 3 ∧ affineCap n = 8) ∨
     (4 ≤ Fintype.card ι ∧ Fintype.card ι ≤ 7 ∧ affineCap n = 9 ∧
       1 + ∑ i, (n i - 1) < affineCap n) ∨
     (Fintype.card ι = 8 ∧ affineCap n = 9 ∧ affineCap n = 1 + ∑ i, (n i - 1)) ∨
     (9 ≤ Fintype.card ι ∧ 9 < affineCap n ∧ affineCap n = 1 + ∑ i, (n i - 1))) := by
  have hn : ∀ i, 2 ≤ n i := fun i => (hb i).ge
  have hu : univ.sup n ≤ 2 := Finset.sup_le fun i _ => (hb i).le
  have hl := sup_dim_ge hd hn
  have t := (binary_dims hn hu).2
  refine ⟨by omega,t,?_⟩
  rw [affineCap,t]
  split <;> omega

omit [DecidableEq ι] in
theorem affine_ties_iff (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) :
    (affineCap n = 1 + ∑ i, (n i - 1) ∧
      (affineCap n = 4 * univ.sup n ∨ (affineCap n = 9 ∧ 4 ≤ Fintype.card ι))) ↔
    (3 ≤ univ.sup n ∧ (1 + ∑ i, (n i - 1)) = 4 * univ.sup n) ∨
      ((∀ i, n i = 2) ∧ Fintype.card ι = 8) := by
  constructor
  · rintro ⟨ht,e|⟨e,_⟩⟩
    · have := large_of_tangent_cap hd hn ht
      exact .inl ⟨by omega,ht.symm.trans e⟩
    · obtain ⟨b,_,_⟩ := (cap_nine hd hn).mp e
      have t := (binary_extremal_cases hd b).2.1
      exact .inr ⟨b,by omega⟩
  · rintro (⟨hl,t⟩|⟨b,d⟩)
    · unfold affineCap
      split <;> omega
    have e := (cap_nine hd hn).mpr ⟨b,by omega,by omega⟩
    have t := (binary_extremal_cases hd b).2.1
    exact ⟨by omega,.inr ⟨e,by omega⟩⟩

theorem extremal_ties (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) (ht : affineCap n = 1 + ∑ i, (n i - 1))
    (hh : affineCap n = 4 * univ.sup n ∨ (affineCap n = 9 ∧ 4 ≤ Fintype.card ι)) :
    ∃ S T : Set (Arr n K), Candidate S ∧ Candidate T ∧
      finrank K (diffSpan K S) = affineCap n ∧ finrank K (diffSpan K T) = affineCap n ∧
      LowRank (diffSpan K S) ∧ HighRank T ∧ diffSpan K S ≠ diffSpan K T ∧
      IsTangent (diffSpan K S) ∧
      ((affineCap n = 4 * univ.sup n ∧ IsProductExtremal T) ∨
       (affineCap n = 9 ∧ IsFour T)) := by
  let v : Tangent.Factors n K := fun _ _ => 1
  let S := (↑(Tangent.space v) : Set (Arr n K))
  have hs : IsTangent (diffSpan K S) := by
    rw [show diffSpan K S = _ from diffSpan_submodule (Tangent.space v)]
    exact ⟨fun i => ⟨0,by have := hn i;omega⟩,v,fun _ => rfl,rfl⟩
  have hdim := hs.finrank_eq.trans ht.symm
  have big := large_of_tangent_cap hd hn ht
  have cs := tangent_converse (irred_submodule (Tangent.space v)) hs (big.trans_eq hdim.symm)
  have high : ∃ T : Set (Arr n K), Candidate T ∧ HighRank T ∧
      affineCap n ≤ finrank K (diffSpan K T) := by
    rcases hh with e|⟨e,h4⟩
    · rw [e]
      exact product_example_high K hd hn (by omega)
    rw [e]
    exact four_example_high K h4 hn
  obtain ⟨T,ct,ht',le⟩ := high
  have hdim' := le_antisymm (affine_upper hn ct) le
  have ne : diffSpan K S ≠ diffSpan K T := by
    intro e
    exact highRank_iff.mp ht' (e ▸ hs.lowRank)
  refine ⟨S,T,cs,ct,hdim,hdim',hs.lowRank,ht',ne,hs,?_⟩
  obtain ⟨I,hI⟩ := ht'
  exact (high_extremal ct (I := I) hI hdim').imp_right fun h => ⟨h.1,h.2.1⟩

end IrreducibleTensorCenters
