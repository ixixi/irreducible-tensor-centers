module

public import IrreducibleTensorCenters.TangentCut

/-! # Compatibility of the normalized compression coefficients -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.Tangent

open Finset Function Module
variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [DecidableEq ι] [Field K]
variable {c : Word n} {W : Submodule K (Arr n K)} {P : Finset (Letter c)}
variable {I J : Finset ι}

omit [Fintype ι] in
theorem part_inside (I : Finset ι) (c x : Word n) : Inside c I (part c I x) :=
  fun j hj => by simp [hj]

omit [Fintype ι] in
theorem Inside.subpart {x : Word n} (hx : Inside c I x) (J : Finset ι) :
    Inside c I (part c J x) := fun j hj => by simp [hx j hj]

theorem splice_letters {p q : Letter c} (pi : p.1 ∈ I) (pj : p.1 ∈ J)
    (qi : q.1 ∈ Iᶜ) (qj : q.1 ∈ Jᶜ) :
    splice I (atLetter c p) (atLetter c q) = splice J (atLetter c p) (atLetter c q) := by
  funext i
  by_cases a : i = p.1
  · subst i; simp [splice,pi,pj]
  by_cases b : i = q.1
  · subst i; simp [splice,mem_compl.mp qi,mem_compl.mp qj]
  simp [splice,atLetter,a,b]

namespace Frame

private theorem positive_overlap (h : Frame W c P) (d : Pair W c I) (e : Pair W c J)
    {p q : Letter c} (hp : p ∈ P) (pi : p.1 ∈ I) (pj : p.1 ∈ J)
    (hq : q ∈ P) (qi : q.1 ∈ Iᶜ) (qj : q.1 ∈ Jᶜ) :
    d.a (atLetter c p) = e.a (atLetter c p) := by
  obtain ⟨w,hw,hc,h1,h0⟩ := h.pick q hq
  have hpq : p ≠ q := by rintro rfl; exact mem_compl.mp qi pi
  have r := d.rule w hw _ _ (Inside.letter pi) (Inside.letter qi)
  rw [splice_letters pi pj qi qj,e.rule w hw _ _ (Inside.letter pj) (Inside.letter qj)] at r
  simpa [hc,h1,h0 p hp hpq] using r.symm

private theorem pivot (h : Frame W c P) [Infinite K] (low : LowRank W)
    (gi : Good W P I) (gj : Good W P J) (d : Pair W c I) (e : Pair W c J)
    {p : Letter c} (hp : p ∈ P) (pi : p.1 ∈ I) (pj : p.1 ∈ J) :
    d.a (atLetter c p) = e.a (atLetter c p) := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (onSide P Iᶜ).card from by have := gi.compl.two; omega)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (onSide P Jᶜ).card from by have := gj.compl.two; omega)
  obtain ⟨hq,qi⟩ := mem_side.mp hq
  obtain ⟨hr,rj⟩ := mem_side.mp hr
  obtain ⟨B,pb,qb,rb,gb⟩ := h.bridge (p := q) (q := r) p.1
    (fun t => mem_compl.mp qi (t ▸ pi)) (fun t => mem_compl.mp rj (t ▸ pj))
  obtain ⟨f⟩ := h.pair low gb
  exact (h.positive_overlap d f hp pi pb hq qi (mem_compl.mpr qb)).trans
    (h.positive_overlap f e hp pb pj hr (mem_compl.mpr rb) rj)

private theorem overlap (h : Frame W c P) [Infinite K] (low : LowRank W)
    (gi : Good W P I) (gj : Good W P J) (d : Pair W c I) (e : Pair W c J)
    {p q : Letter c} (pi : p.1 ∈ I) (pj : p.1 ∈ J)
    (hq : q ∈ P) (qi : q.1 ∈ Iᶜ) (qj : q.1 ∈ Jᶜ) :
    d.a (atLetter c p) = e.a (atLetter c p) := by
  have be : d.b (atLetter c q) = e.b (atLetter c q) :=
    h.pivot low gi.compl gj.compl d.rev e.rev hq qi qj
  obtain ⟨w,hw,hc,h1,-⟩ := h.pick q hq
  have r := d.rule w hw _ _ (Inside.letter pi) (Inside.letter qi)
  rw [splice_letters pi pj qi qj,e.rule w hw _ _ (Inside.letter pj) (Inside.letter qj)] at r
  simpa [be,hc,h1] using r.symm

theorem aligned (h : Frame W c P) [Infinite K] (low : LowRank W)
    (gi : Good W P I) (gj : Good W P J) (d : Pair W c I) (e : Pair W c J)
    (p : Letter c) (pi : p.1 ∈ I) (pj : p.1 ∈ J) :
    d.a (atLetter c p) = e.a (atLetter c p) := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (onSide P Iᶜ).card from by have := gi.compl.two; omega)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (onSide P Jᶜ).card from by have := gj.compl.two; omega)
  obtain ⟨hq,qi⟩ := mem_side.mp hq
  obtain ⟨hr,rj⟩ := mem_side.mp hr
  obtain ⟨B,pb,qb,rb,gb⟩ := h.bridge (p := q) (q := r) p.1
    (fun t => mem_compl.mp qi (t ▸ pi)) (fun t => mem_compl.mp rj (t ▸ pj))
  obtain ⟨f⟩ := h.pair low gb
  exact (h.overlap low gi gb d f pi pb hq qi (mem_compl.mpr qb)).trans
    (h.overlap low gb gj f e pb pj hr (mem_compl.mpr rb) rj)

theorem factors (h : Frame W c P) [Infinite K] (low : LowRank W) (hd : 3 ≤ Fintype.card ι) :
    ∃ v : Factors n K, (∀ i, v i (c i) = 1) ∧
      ∀ I, Good W P I → ∀ d : Pair W c I, ∀ p : Letter c, p.1 ∈ I →
        d.a (atLetter c p) = v p.1 p.2.val := by
  have ex (i : ι) : ∃ I, i ∈ I ∧ Good W P I ∧ Nonempty (Pair W c I) := by
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    obtain ⟨I,hi,_,hg⟩ := h.separate i j hj.symm
    exact ⟨I,hi,hg.good,h.pair low hg.good⟩
  choose I hi hg he using ex
  let d (i) := Classical.choice (he i)
  refine ⟨fun i p => (d i).a (update c i p),fun i => ?_,?_⟩
  · dsimp only; rw [update_eq_self]; exact (d i).first
  intro J hj e p hp
  exact h.aligned low hj (hg p.1) e (d p.1) p hp (hi p.1)

/-- Split a word supported on I using another cut. A single extra letter on
the opposite side detects the coefficient without changing bases. -/
private theorem split_left (d : Pair W c I) (e : Pair W c J)
    {x : Word n} (hx : Inside c I x) {p : Letter c} (pi : p.1 ∈ Iᶜ) (pj : p.1 ∈ Jᶜ)
    {w} (hw : w ∈ W) (hc : w c = 0) (ha : w (part c J x) = 0)
    (hb : w (part c Jᶜ x) = 0) (hp : w (atLetter c p) ≠ 0) :
    d.a x = e.a (part c J x) * d.a (part c Jᶜ x) := by
  let y := atLetter c p
  have hz : w x = 0 := by rw [e.parts hw x,ha,hb,hc]; ring
  have eq : splice I x y = splice J (part c J x) (splice I (part c Jᶜ x) y) := by
    funext j
    by_cases ij : j ∈ I <;> by_cases jj : j ∈ J
    · simp [splice,ij,jj]
    · simp [splice,ij,jj]
    · have h1 : y j = c j := Inside.letter pj j (by simpa using jj)
      simp [splice,ij,jj,h1,hx j ij]
    · simp [splice,ij,jj]
  have outer : Inside c Jᶜ (splice I (part c Jᶜ x) y) := by
    intro i hi
    have : y i = c i := Inside.letter pj i hi
    simp [splice,hi,this]
  have r := d.rule w hw x y hx (Inside.letter pi)
  rw [eq,e.rule w hw _ _ (part_inside _ _ _) outer,
    d.rule w hw _ _ (hx.subpart _) (Inside.letter pi),hz,ha,hb,hc] at r
  exact mul_right_cancel₀ hp (by simpa [y,mul_assoc] using r.symm)

theorem multiplicative (h : Frame W c P) (gi : Strong P I) (d : Pair W c I)
    (e : Pair W c J) {x : Word n} (hx : Inside c I x) :
    d.a x = e.a (part c J x) * d.a (part c Jᶜ x) ∨
    d.a x = e.b (part c Jᶜ x) * d.a (part c J x) := by
  obtain ⟨p,hp,w,hw,h0,ha,hb,hw'⟩ := h.avoid_two gi.2 (part c J x) (part c Jᶜ x)
  have pi := (mem_side.mp hp).2
  by_cases pj : p.1 ∈ Jᶜ
  · exact .inl (split_left d e hx pi pj hw h0 ha hb hw')
  · have a := split_left d e.rev hx pi (mem_compl.mpr pj) hw h0 hb (by simpa using ha) hw'
    right
    simpa only [Pair.rev,compl_compl] using a

end Frame
end IrreducibleTensorCenters.Tangent
