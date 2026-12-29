module

public import IrreducibleTensorCenters.ExtremalBinary
public import IrreducibleTensorCenters.TangentLarge
public import IrreducibleTensorCenters.RigidConverse

/-! # All affine-extremal types, including ties -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}

def ExtremalTypes (S : Set (Arr n K)) : Prop :=
  (affineCap n = 1 + ∑ i, (n i - 1) ∧ IsTangent (diffSpan K S)) ∨
  (affineCap n = 4 * univ.sup n ∧ IsProductExtremal S) ∨
  (affineCap n = 9 ∧ IsFour S ∧ finrank K (diffSpan K S) = 9) ∨
  (affineCap n = 8 ∧ diffSpan K S = ⊤ ∧ ¬ ∃ D, IsCenter S D)

omit [Infinite K] in
theorem high_extremal (hc : Candidate S) (hw : Detects S I)
    (hh : finrank K (diffSpan K S) = affineCap n) :
    (affineCap n = 4 * univ.sup n ∧ IsProductExtremal S) ∨
    (affineCap n = 9 ∧ IsFour S ∧ finrank K (diffSpan K S) = 9) := by
  have he : 4 * univ.sup n ≤ finrank K (diffSpan K S) := by
    rw [hh,affineCap]
    omega
  have prod (J) (d : Detects S J) (l : SingleSide S J) (r : DoubleSide S Jᶜ) :
      affineCap n = 4 * univ.sup n ∧ IsProductExtremal S :=
    ⟨hh.symm.trans (product_shape_of_sides l r he).1,product_forward hc d l r he⟩
  rcases exceptional hc.1 hc.2.1 hw hc.2.2 with ⟨l,r,a,b⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · have t := diffSpan_dim_le S I
    rw [a,b] at t
    have f := l.dim
    omega
  · exact .inl (prod I hw l r)
  · exact .inl (prod Iᶜ hw.compl r (by simpa))
  · have eq : (active S).card = 4 := by rw [active_card S I,l.size,r.size]
    have h4 : 4 ≤ Fintype.card ι := eq.ge.trans (active S).card_le_univ
    have hu := four_exception_bound hc.1 hc.2.1 hw hc.2.2 l r
    have hl : 9 ≤ affineCap n := by rw [affineCap,ite_eq_left h4];omega
    exact .inr ⟨by omega,four_rigid hc ⟨I,hw⟩ eq (by omega),by omega⟩

omit [Infinite K] [DecidableEq ι] in
theorem large_of_tangent_cap (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (ht : affineCap n = 1 + ∑ i, (n i - 1)) :
    max (2 * univ.sup n) 8 < affineCap n := by
  rcases cap_gap hd hn with e|e
  · obtain ⟨d,h⟩ := (cap_eight hd hn).mp e.le
    simp [h,d] at ht
    omega
  exact e

theorem extremal_affine_types (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (hi : Irred id S) :
    (Candidate S ∧ finrank K (diffSpan K S) = affineCap n) ↔ ExtremalTypes S := by
  constructor
  · rintro ⟨hc,hh⟩
    rcases cap_gap hd hn with he|he
    · obtain ⟨d,dn⟩ := (cap_eight hd hn).mp he.le
      exact .inr (.inr (.inr ⟨he,(binary_full d dn).mp (hh.trans he),hc.2.2⟩))
    by_cases h : HighRank S
    · obtain ⟨I,hw⟩ := h
      exact .inr ((high_extremal hc hw hh).imp_right Or.inl)
    have lo : LowRank (diffSpan K S) := of_not_not (highRank_iff.not.mp h)
    have le : 1 + ∑ i, (n i - 1) ≤ finrank K (diffSpan K S) := by rw [hh,affineCap];omega
    have ht := lowRank_tangent hd hn _ lo (by omega) le
    exact .inl ⟨hh.symm.trans ht.finrank_eq,ht⟩
  · rintro (⟨e,t⟩|⟨e,p⟩|⟨e,r,h⟩|⟨e,w,c⟩)
    · have hh := t.finrank_eq.trans e.symm
      exact ⟨tangent_converse hi t (by rw [hh];exact large_of_tangent_cap hd hn e),hh⟩
    · refine ⟨product_converse hi p,?_⟩
      obtain ⟨i,_,h,_⟩ := p
      exact h.trans e.symm
    · exact ⟨four_converse hi r h,h.trans e.symm⟩
    · obtain ⟨d,dn⟩ := (cap_eight hd hn).mp e.le
      exact ⟨⟨hi,fun _ _ _ _ _ => binary_low d dn _ _,c⟩,((binary_full d dn).mpr w).trans e.symm⟩

end IrreducibleTensorCenters
