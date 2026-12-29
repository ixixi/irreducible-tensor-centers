module

public import IrreducibleTensorCenters.ModelCone

/-! # Counting a ball at any word, and the cases of fewer than three axes -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Tangent Function
variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [Field K]

namespace CutWords
variable [DecidableEq ι]

omit [Fintype ι] in
theorem entry_injective (c : Word n) : Function.Injective (Cone.entry c) := by
  rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) e
  · rfl
  · exact (v.property (by simpa [Cone.entry,atLetter] using (congrFun e j).symm)).elim
  · exact (u.property (by simpa [Cone.entry,atLetter] using congrFun e i)).elim
  · by_cases h : i = j
    · subst j
      have huv : u = v := Subtype.ext (by simpa [Cone.entry,atLetter] using congrFun e i)
      rw [huv]
    exact (u.property (by simpa [Cone.entry,atLetter,h] using congrFun e i)).elim

omit [Fintype ι] in
theorem range_entry (c : Word n) : Set.range (Cone.entry c) = {x | Near c x} := by
  ext x
  constructor
  · rintro ⟨(_ | ⟨i,u⟩),rfl⟩ j k hj hk
    · exact (hj rfl).elim
    have e (a) (ha : a ≠ i) : Cone.entry c (some ⟨i,u⟩) a = c a := by
      simp [Cone.entry,atLetter,ha]
    exact (not_not.mp (mt (e j) hj)).trans (not_not.mp (mt (e k) hk)).symm
  · intro hx
    by_cases h : x = c
    · exact ⟨none,h.symm⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine ⟨some ⟨i,x i,hi⟩,?_⟩
    funext j
    by_cases e : j = i
    · subst j; simp [Cone.entry,atLetter]
    have he : x j = c j := not_not.mp fun h => e (hx j i h hi)
    simp [Cone.entry,atLetter,e,he]

theorem card_ball (c : Word n) :
    Nat.card {x : Word n // Near c x} = 1 + ∑ i, (n i - 1) := by
  change Nat.card (↑{x | Near c x} : Type) = _
  rw [← range_entry c,← Nat.card_congr (Equiv.ofInjective _ (entry_injective c)),
    Nat.card_eq_fintype_card,Cone.card]

variable [∀ i, NeZero (n i)] {E : Finset (Word n)}

theorem mixed_two_bound (hd : Fintype.card ι < 3) {x : Word n} (hx : x ∈ E)
    {i j : ι} (ij : i ≠ j) (xi : x i ≠ 0) (xj : x j ≠ 0)
    (he : Lower E) (hn : NoThree E) : E.card ≤ 2 * univ.sup n := by
  have binary {a b : ι} (ab : a ≠ b) (ha : ∀ y ∈ E, y a ≠ 0 → x a = y a) :
      E.card ≤ 2 * univ.sup n := by
    let f (u : ↥E) := (u.val b, decide (u.val a = 0))
    have inj : Function.Injective f := by
      intro u v h
      obtain ⟨hb,hv⟩ := Prod.mk.inj h
      have h0 : u.val a = 0 ↔ v.val a = 0 := by simpa using Bool.eq_iff_iff.mp hv
      apply Subtype.ext
      funext k
      by_cases ka : k = a
      · subst k
        by_cases hu : u.val a = 0
        · rw [hu,h0.mp hu]
        exact (ha _ u.property hu).symm.trans (ha _ v.property (mt h0.mpr hu))
      by_cases kb : k = b
      · exact kb ▸ hb
      have le := Finset.card_le_univ ({k,a,b} : Finset ι)
      simp [ka,kb,ab] at le
      omega
    have le := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at le
    have : n b ≤ univ.sup n := le_sup (mem_univ b)
    omega
  by_cases bi : ∀ y ∈ E, y i ≠ 0 → x i = y i
  · exact binary ij bi
  push Not at bi
  obtain ⟨y,hy,yi,ne⟩ := bi
  exact binary ij.symm (fun z hz zj => by_contra fun e =>
    obstruction he hn hx ij xi xj hy hz yi zj ij ij.symm ij (fun _ => ne) (fun _ => e))

theorem count_few (hd : Fintype.card ι < 3) (he : Lower E) (hn : NoThree E) :
    E.card ≤ max (1 + ∑ i, (n i - 1)) (2 * univ.sup n) := by
  by_cases hh : ∀ x ∈ E, Near 0 x
  · apply le_max_of_le_left
    rw [← card_ball (0 : Word n)]
    let f : ↥E → {x : Word n // Near 0 x} := fun x => ⟨x.val,hh _ x.property⟩
    have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    simpa using Nat.card_le_card_of_injective f inj
  unfold Near at hh
  push Not at hh
  obtain ⟨x,hx,i,j,hi,hj,ij⟩ := hh
  exact le_max_of_le_right (mixed_two_bound hd hx ij hi hj he hn)

end CutWords

open CutWords
theorem lowRank_few [dec : DecidableEq ι] (hd : Fintype.card ι < 3)
    (hn : ∀ i, 2 ≤ n i) (W : Submodule K (Arr n K)) (h : LowRank W) :
    Module.finrank K W ≤ max (1 + ∑ i, (n i - 1)) (2 * univ.sup n) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  let lo : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hdec : dec = lo.toDecidableEq := Subsingleton.elim _ _
  subst dec
  obtain ⟨F,eq,hf,hl⟩ := compress _ (noThree_leads W h)
  exact (finrank_le_card_leads W).trans (eq ▸ count_few hd hl hf)

theorem empty_sup [IsEmpty ι] (n : ι → ℕ) : univ.sup n = 0 := by simp

end IrreducibleTensorCenters
