module

public import IrreducibleTensorCenters.TangentAlign

/-! # Rigidity above the sharp low-rank threshold -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Module Function Submodule
variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [Field K] [Infinite K]
variable [dec : DecidableEq ι]

namespace Tangent.Frame
variable {c : Word n} {W : Submodule K (Arr n K)} {P : Finset (Letter c)}

theorem factor (h : Frame W c P) (low : LowRank W)
    {v : Factors n K} (hv : ∀ i, v i (c i) = 1)
    (ha : ∀ I, Good W P I → ∀ d : Pair W c I, ∀ p : Letter c, p.1 ∈ I →
        d.a (atLetter c p) = v p.1 p.2.val)
    (x : Word n) (I : Finset ι) (gi : Strong P I) (d : Pair W c I) (hx : Inside c I x) :
    d.a x = product v x := by
  induction hh : (places c x).card using Nat.strong_induction_on generalizing x I with
  | h m ih =>
    by_cases ne : x = c
    · subst x
      exact d.first.trans (prod_eq_one (fun i _ => hv i)).symm
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    by_cases h2 : ∃ j, i ≠ j ∧ x j ≠ c j
    · obtain ⟨j,ij,hj⟩ := h2
      obtain ⟨J,hI,hJ,gj⟩ := h.separate i j ij
      obtain ⟨e⟩ := h.pair low gj.good
      have a := ih _ ((part_lt J hJ hj).trans_eq hh) (part c J x)
      have b := ih _ ((part_lt Jᶜ (by simpa using hI) hi).trans_eq hh) (part c Jᶜ x)
      rw [product_split v hv J x]
      rcases h.multiplicative gi d e hx with eq|eq
      · rw [eq,a J gj e (part_inside _ _ _) rfl,b I gi d (hx.subpart _) rfl]
      · have right : e.b (part c Jᶜ x) = product v (part c Jᶜ x) :=
          b Jᶜ gj.compl e.rev (part_inside _ _ _) rfl
        rw [eq,right,a I gi d (hx.subpart _) rfl,mul_comm]
    · let p : Letter c := ⟨i,x i,hi⟩
      have e : x = atLetter c p := by
        funext j
        by_cases ji : j = i
        · subst j; simp [p,atLetter]
        have : x j = c j := by_contra fun a => h2 ⟨j,Ne.symm ji,a⟩
        simp [p,atLetter,ji,this]
      have pi : p.1 ∈ I := by_contra fun a => hi (hx i a)
      exact (congrArg d.a e).trans ((ha I gi.good d p pi).trans
        ((product_update v hv p.1 p.2.val).symm.trans (congrArg (product v) e.symm)))

theorem into_space (h : Frame W c P) (low : LowRank W) (hd : 3 ≤ Fintype.card ι) :
    ∃ U, IsTangent U ∧ W ≤ U := by
  obtain ⟨v,hv,ha⟩ := h.factors low hd
  refine ⟨space v,⟨c,v,hv,rfl⟩,?_⟩
  intro w hw
  obtain ⟨u,hu⟩ := extend hv (fun p => w (p.elim c (atLetter c)))
  suffices w = u.val by rw [this]; exact u.property
  refine determine hv u.property (congrFun hu.symm none)
    (fun p => congrFun hu.symm (some p)) ?_
  intro x i j ij
  obtain ⟨I,hi,hj,gi⟩ := h.separate i j ij
  obtain ⟨d⟩ := h.pair low gi.good
  refine ⟨I,hi,hj,?_⟩
  have a := h.factor low hv ha _ I gi d (part_inside I c x)
  have b : d.b (part c Iᶜ x) = product v (part c Iᶜ x) :=
    h.factor low hv ha _ Iᶜ gi.compl d.rev (part_inside Iᶜ c x)
  rw [d.parts hw x,a,b]

end Tangent.Frame

/-- The bound is strict. The space need not have maximal dimension. -/
theorem large_lowRank_tangent (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (W : Submodule K (Arr n K)) (h : LowRank W)
    (hlarge : max (2 * Finset.univ.sup n) 8 < finrank K W) :
    ∃ U, IsTangent U ∧ W ≤ U := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  let lo : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hdec : dec = lo.toDecidableEq := Subsingleton.elim _ _
  subst dec
  obtain ⟨c,P,f⟩ := Tangent.get_frame h hlarge
  exact f.into_space h hd

theorem lowRank_tangent (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (W : Submodule K (Arr n K)) (h : LowRank W)
    (hlarge : max (2 * Finset.univ.sup n) 8 < finrank K W)
    (heq : 1 + ∑ i, (n i - 1) ≤ finrank K W) : IsTangent W := by
  obtain ⟨U,hU,le⟩ := large_lowRank_tangent hd hn W h hlarge
  exact (eq_of_le_of_finrank_le le (hU.finrank_eq.trans_le heq)).symm ▸ hU

end IrreducibleTensorCenters
