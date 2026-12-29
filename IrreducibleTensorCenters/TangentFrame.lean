module

public import IrreducibleTensorCenters.Tangent
public import IrreducibleTensorCenters.LowBall

/-! # Independent one-letter coordinates and balanced cuts -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.Tangent

open Finset Function Module
variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [Field K]
variable {c : Word n} {W : Submodule K (Arr n K)}

open scoped Classical in
def central (W : Submodule K (Arr n K)) (c : Word n) :=
  if ∃ w ∈ W, w c ≠ 0 then 1 else 0

/-- No change of basis is needed when the central coordinate vanishes. -/
structure Frame [DecidableEq ι] (W : Submodule K (Arr n K)) (c : Word n) (P : Finset (Letter c)) : Prop where
  many : max (2 * univ.sup n) 8 < P.card + central W c
  pick : ∀ p ∈ P, ∃ w ∈ W, w c = 0 ∧ w (atLetter c p) = 1 ∧
    ∀ q ∈ P, q ≠ p → w (atLetter c q) = 0

variable {P : Finset (Letter c)}

theorem get_frame [LinearOrder ι] [∀ i, NeZero (n i)] (h : LowRank W)
    (hh : max (2 * univ.sup n) 8 < finrank K W) : ∃ c P, Frame W c P := by
  classical
  obtain ⟨c,hc⟩ := CutWords.large_near (CutWords.noThree_leads W h) (by rwa [card_leads])
  let sep (P : Finset (Letter c)) :=
    ∀ w ∈ W, w c = 0 → (∀ p ∈ P, w (atLetter c p) = 0) → w = 0
  let s := univ.filter sep
  have hfull : sep univ := by
    intro w hw hw0 hs
    by_contra e
    obtain ⟨x,hx⟩ := exists_lead e
    have near := hc x (mem_leads.mpr ⟨w,hw,hx⟩)
    apply hx.1
    by_cases hxc : x = c
    · rwa [hxc]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxc
    have ha : atLetter c ⟨i,x i,hi⟩ = x := by
      funext j
      by_cases e : j = i
      · subst j; simp [atLetter]
      have : x j = c j := by_contra fun a => e (near j i a hi)
      simp [atLetter,e,this]
    simpa only [ha] using hs ⟨i,x i,hi⟩ (mem_univ _)
  obtain ⟨P,hp,hmin⟩ := s.exists_min_image card ⟨univ,mem_filter.mpr ⟨mem_univ _,hfull⟩⟩
  have sp := (mem_filter.mp hp).2
  refine ⟨c,P,?_,?_⟩
  · let g : W →ₗ[K] (↥P → K) :=
      { toFun := fun w p => w.val (atLetter c p.val)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let f : W →ₗ[K] K :=
      { toFun := fun w => w.val c
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    apply lt_of_lt_of_le hh
    unfold central
    split <;> rename_i hz
    · have inj : Injective (g.prod f) := by
        rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
        intro w e
        exact Subtype.ext (sp w w.property (congrArg Prod.snd e)
          (fun p hp => congrFun (congrArg Prod.fst e) ⟨p,hp⟩))
      simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj
    · have inj : Injective g := by
        rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
        intro w e
        exact Subtype.ext (sp w w.property (by_contra fun a => hz ⟨w,w.property,a⟩)
          (fun p hp => congrFun e ⟨p,hp⟩))
      simpa using LinearMap.finrank_le_finrank_of_injective inj
  · intro p hp
    have hns : ¬sep (P.erase p) := fun hs =>
      (not_le_of_gt (card_erase_lt_of_mem hp)) (hmin _ (mem_filter.mpr ⟨mem_univ _,hs⟩))
    unfold sep at hns
    push Not at hns
    obtain ⟨w,hw,h0,he,hn⟩ := hns
    have ne : w (atLetter c p) ≠ 0 := by
      intro z
      apply hn (sp w hw h0 _)
      intro q hq
      by_cases e : q = p
      · rwa [e]
      exact he q (mem_erase.mpr ⟨e,hq⟩)
    refine ⟨_, W.smul_mem (w (atLetter c p))⁻¹ hw, by simp [h0],by simp [ne],?_⟩
    intro q hq e
    simp [he q (mem_erase.mpr ⟨e,hq⟩)]

variable [DecidableEq ι]
namespace Frame

def weight (P : Finset (Letter c)) (i : ι) := (P.filter fun q => q.1 = i).card
def onSide (P : Finset (Letter c)) (I : Finset ι) := P.filter fun q => q.1 ∈ I

def Good (W : Submodule K (Arr n K)) (P : Finset (Letter c)) (I : Finset ι) :=
  3 ≤ (onSide P I).card + central W c ∧ 3 ≤ (onSide P Iᶜ).card + central W c

def Strong (P : Finset (Letter c)) (I : Finset ι) :=
  3 ≤ (onSide P I).card ∧ 3 ≤ (onSide P Iᶜ).card

omit [Fintype ι] in
@[simp] theorem mem_side {I : Finset ι} {q : Letter c} :
    q ∈ onSide P I ↔ q ∈ P ∧ q.1 ∈ I := mem_filter

omit [Fintype ι] in
theorem side_sum (I : Finset ι) : (onSide P I).card = ∑ i ∈ I, weight P i :=
  (sum_card_fiberwise_eq_card_filter P I (fun q => q.1)).symm

theorem mass (I : Finset ι) : (onSide P I).card + (onSide P Iᶜ).card = P.card := by
  simpa [onSide] using card_filter_add_card_filter_not (s := P) (fun q => q.1 ∈ I)

omit [Fintype ι] [DecidableEq ι] in
theorem central_le (W : Submodule K (Arr n K)) (c : Word n) : central W c ≤ 1 := by
  unfold central; split <;> omega

theorem Good.compl {I : Finset ι} (h : Good W P I) : Good W P Iᶜ :=
  ⟨h.2,by simpa using h.1⟩

theorem Strong.compl {I : Finset ι} (h : Strong P I) : Strong P Iᶜ :=
  ⟨h.2,by simpa using h.1⟩

theorem Strong.good {I : Finset ι} (h : Strong P I) : Good W P I :=
  ⟨h.1.trans (Nat.le_add_right _ _),h.2.trans (Nat.le_add_right _ _)⟩

theorem Good.two {I : Finset ι} (h : Good W P I) : 2 ≤ (onSide P I).card := by
  have := central_le W c
  have := h.1
  omega

omit [Fintype ι] in
theorem weight_bound (P : Finset (Letter c)) (i : ι) : weight P i < n i := by
  let f (p : Letter c) := atLetter c p i
  let A := (univ : Finset (Fin (n i))).erase (c i)
  have le : weight P i ≤ A.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨j,p,hp⟩ h
      obtain rfl : j = i := (mem_filter.mp h).2
      simpa [A,f,atLetter] using hp
    · rintro ⟨j,p,hp⟩ h ⟨k,q,hq⟩ h' e
      obtain rfl : j = i := (mem_filter.mp h).2
      obtain rfl : k = j := (mem_filter.mp h').2
      have : p = q := by simpa [f,atLetter] using e
      subst q; rfl
  have hi := (c i).isLt
  simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  omega

theorem size (h : Frame W c P) : 8 ≤ P.card ∧ ∀ i, 2 * weight P i + 2 ≤ P.card := by
  have := h.many
  have := central_le W c
  refine ⟨by omega,fun i => ?_⟩
  have := weight_bound P i
  have : n i ≤ univ.sup n := le_sup (mem_univ i)
  omega

/-- Enlarge a seed without using the excluded axis, stopping as soon as
three independent one-letter coordinates are available. -/
theorem enlarge (h : Frame W c P) (k : ι) (A : Finset ι) (hk : k ∉ A)
    (ha : (onSide P A).card < 3) :
    ∃ I, A ⊆ I ∧ k ∉ I ∧ Strong P I := by
  let s := univ.filter (fun I : Finset ι => A ⊆ I ∧ k ∉ I ∧ 3 ≤ (onSide P I).card)
  have nonempty : s.Nonempty := by
    refine ⟨{k}ᶜ, mem_filter.mpr ⟨mem_univ _,?_,by simp,?_⟩⟩
    · intro i hi
      simp only [mem_compl,mem_singleton]
      exact fun e => hk (e ▸ hi)
    · have m := mass (P := P) {k}
      rw [side_sum,sum_singleton] at m
      have := h.size.1
      have := h.size.2 k
      omega
  obtain ⟨I,hI,hmin⟩ := s.exists_min_image card nonempty
  obtain ⟨hAI,hkI,hle⟩ := (mem_filter.mp hI).2
  refine ⟨I,hAI,hkI,hle,?_⟩
  obtain ⟨i,hi,hni⟩ : ∃ i ∈ I, i ∉ A := by
    by_contra! sub
    have : I = A := Subset.antisymm sub hAI
    subst I; omega
  have small : (onSide P (I.erase i)).card < 3 := by
    by_contra! he
    apply (not_le_of_gt (card_erase_lt_of_mem hi)) (hmin _ _)
    exact mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨hAI,hni⟩,
      fun e => hkI (mem_of_mem_erase e),he⟩
  have m := mass (P := P) I
  rw [side_sum,← add_sum_erase _ (weight P) hi] at m
  rw [side_sum] at small
  have := h.size.1
  have := h.size.2 i
  omega

theorem separate (h : Frame W c P) (i j : ι) (ij : i ≠ j) :
    ∃ I, i ∈ I ∧ j ∉ I ∧ Strong P I := by
  by_cases hi : 3 ≤ (onSide P {i}).card
  · refine ⟨{i},by simp,by simp [ij.symm],hi,?_⟩
    have m := mass (P := P) {i}
    rw [side_sum,sum_singleton] at m
    have := h.size.1
    have := h.size.2 i
    omega
  obtain ⟨I,hI,hj,hs⟩ := h.enlarge j {i} (by simp [ij.symm]) (lt_of_not_ge hi)
  exact ⟨I,hI (by simp),hj,hs⟩

theorem bridge (h : Frame W c P) (i : ι) {p q : Letter c}
    (ip : i ≠ p.1) (iq : i ≠ q.1) :
    ∃ I, i ∈ I ∧ p.1 ∉ I ∧ q.1 ∉ I ∧ Good W P I := by
  let A : Finset ι := {p.1,q.1}
  have hi : i ∉ A := by simp [A,ip,iq]
  by_cases left : 3 ≤ (onSide P A).card + central W c
  · refine ⟨Aᶜ,mem_compl.mpr hi,by simp [A],by simp [A],Good.compl ⟨left,?_⟩⟩
    have := mass (P := P) A
    have le : (onSide P A).card ≤ weight P p.1 + weight P q.1 := by
      rw [side_sum]
      by_cases e : p.1 = q.1
      · simp [A,e]
      · simp [A,e]
    have := h.many
    have := weight_bound P p.1
    have := weight_bound P q.1
    have : n p.1 ≤ univ.sup n := le_sup (mem_univ p.1)
    have : n q.1 ≤ univ.sup n := le_sup (mem_univ q.1)
    omega
  obtain ⟨I,sub,hk,hs⟩ := h.enlarge i A hi (by omega)
  exact ⟨Iᶜ,mem_compl.mpr hk,by simpa using sub (show p.1 ∈ A by simp [A]),
    by simpa using sub (show q.1 ∈ A by simp [A]),hs.compl.good⟩

end Frame
end IrreducibleTensorCenters.Tangent
