module

public import IrreducibleTensorCenters.AffineMatching
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sigma

/-! # The low-rank regime -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
namespace CutWords

open Finset

variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι] [∀ i, NeZero (n i)]

/-- The origin and the words with exactly one nonzero entry. -/
abbrev StarIndex (n : ι → ℕ) [∀ i, NeZero (n i)] :=
  Option (Σ i, {v : Fin (n i) // v ≠ 0})

def starWord : StarIndex n → Word n
  | none => 0
  | some ⟨i,v⟩ => Pi.single i v.val

omit [Fintype ι] in
theorem starWord_injective : Function.Injective (starWord (n := n)) := by
  rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) e
  · rfl
  · exact (v.property (by simpa [starWord] using (congrFun e j).symm)).elim
  · exact (u.property (by simpa [starWord] using congrFun e i)).elim
  · by_cases h : i = j
    · subst j
      have huv : u = v := Subtype.ext (Pi.single_injective i e)
      rw [huv]
    · exact (u.property (by simpa [starWord, Pi.single_eq_of_ne h] using congrFun e i)).elim

omit [DecidableEq ι] in
theorem card_starIndex (n : ι → ℕ) [∀ i, NeZero (n i)] :
    Fintype.card (StarIndex n) = 1 + ∑ i, (n i - 1) := by
  unfold StarIndex
  rw [Fintype.card_option, Fintype.card_sigma, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_subtype_compl (fun v : Fin (n i) => v = 0), Fintype.card_fin]
  simp

theorem starWord_of_sparse (x : Word n) (h : ∀ i j, x i ≠ 0 → x j ≠ 0 → i = j) :
    ∃ a, starWord a = x := by
  by_cases z : ∀ i, x i = 0
  · exact ⟨none, funext fun i => (z i).symm⟩
  push Not at z
  obtain ⟨i,hi⟩ := z
  refine ⟨some ⟨i, x i, hi⟩, ?_⟩
  funext j
  by_cases hj : j = i
  · subst j; simp [starWord]
  · have : x j = 0 := by_contra fun e => hj (h _ _ e hi)
    simp [starWord, Pi.single_eq_of_ne hj, this]

theorem Lower.single {E : Finset (Word n)} (he : Lower E) {x} (hx : x ∈ E) (a : ι) :
    Pi.single a (x a) ∈ E := by
  let q (s : Finset ι) : Word n := fun i => if i ∈ s then 0 else x i
  have hh (s : Finset ι) : q s ∈ E := by
    induction s using Finset.induction_on with
    | empty => simpa [q] using hx
    | @insert i s hi ih =>
      have eq : q (insert i s) = Function.update (q s) i 0 := by
        funext j
        by_cases hj : j = i
        · subst j; simp [q]
        · simp [q, hj]
      rw [eq]
      by_cases h : q s i = 0
      · rwa [← h, Function.update_eq_self]
      exact he _ ih _ _ (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h))
  have eq : q (univ.erase a) = Pi.single a (x a) := by
    funext j
    by_cases hj : j = a
    · subst j; simp [q]
    · simp [q, hj]
  rw [← eq]
  exact hh _

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (n i)] in
theorem sep {I : Finset ι} {x y z : Word n}
    (a : ∃ j ∈ I, x j ≠ y j) (b : ∃ j ∈ I, x j ≠ z j) (c : ∃ j ∈ I, y j ≠ z j) :
    Separates I ![x,y,z] := by
  obtain ⟨i,hi,ai⟩ := a
  obtain ⟨j,hj,bj⟩ := b
  obtain ⟨k,hk,ck⟩ := c
  intro p q hp
  fin_cases p <;> fin_cases q <;> first
    | rfl
    | exact (ai (hp i hi)).elim
    | exact (ai (hp i hi).symm).elim
    | exact (bj (hp j hj)).elim
    | exact (bj (hp j hj).symm).elim
    | exact (ck (hp k hk)).elim
    | exact (ck (hp k hk).symm).elim

variable {E : Finset (Word n)}

theorem obstruction (he : Lower E) (hn : NoThree E) {x : Word n} (hx : x ∈ E)
    {i j : ι} (ij : i ≠ j) (xi : x i ≠ 0) (xj : x j ≠ 0)
    {y z : Word n} (hy : y ∈ E) (hz : z ∈ E)
    {a b : ι} (ya : y a ≠ 0) (zb : z b ≠ 0)
    (aj : a ≠ j) (bi : b ≠ i) (ab : a ≠ b)
    (ai : a = i → x i ≠ y i) (bj : b = j → x j ≠ z j) : False := by
  let Y : Word n := Pi.single a (y a)
  let Z : Word n := Pi.single b (z b)
  have hxy : x i ≠ Y i := by
    by_cases e : a = i
    · subst a; simpa [Y] using ai rfl
    · simpa [Y, Pi.single_eq_of_ne (Ne.symm e)] using xi
  have hxz : x j ≠ Z j := by
    by_cases e : b = j
    · subst b; simpa [Z] using bj rfl
    · simpa [Z, Pi.single_eq_of_ne (Ne.symm e)] using xj
  apply hn {i,a} ![x,Y,Z]
  · intro k
    fin_cases k
    · exact hx
    · exact he.single hy a
    · exact he.single hz b
  · apply sep ⟨i, by simp, hxy⟩
    · exact ⟨i, by simp, by simpa [Z, Pi.single_eq_of_ne bi.symm] using xi⟩
    · exact ⟨a, by simp, by simpa [Y,Z, Pi.single_eq_of_ne ab] using ya⟩
  · refine sep ?_ ⟨j, by simp [ij.symm, aj.symm], hxz⟩ ?_
    · exact ⟨j, by simp [ij.symm,aj.symm], by simpa [Y, Pi.single_eq_of_ne aj.symm] using xj⟩
    · exact ⟨b, by simp [bi, ab.symm], by simpa [Y,Z, Pi.single_eq_of_ne ab.symm] using zb.symm⟩

private theorem mixed_card (he : Lower E) (hn : NoThree E) {x : Word n} (hx : x ∈ E)
    {i j : ι} (ij : i ≠ j) (xi : x i ≠ 0) (xj : x j ≠ 0) :
    E.card ≤ 4 * univ.sup n := by
  let limited (a : ι) := ∀ y ∈ E, y a ≠ 0 → x a = y a
  have pick : ∃ k : ι, (i ≠ k → limited i) ∧ (j ≠ k → limited j) ∧
      ∀ a, a ≠ i → a ≠ j → a ≠ k → ∀ y ∈ E, y a = 0 := by
    by_cases h : ∃ k, k ≠ i ∧ k ≠ j ∧ ∃ z ∈ E, z k ≠ 0
    · obtain ⟨k,ki,kj,z,hz,zk⟩ := h
      refine ⟨k,?_,?_,?_⟩
      · intro _ y hy yi
        exact by_contra fun e =>
          obstruction he hn hx ij xi xj hy hz yi zk ij ki ki.symm (fun _ => e) (fun h => (kj h).elim)
      · intro _ y hy yj
        exact by_contra fun e =>
          obstruction he hn hx ij xi xj hz hy zk yj kj ij.symm kj (fun h => (ki h).elim) (fun _ => e)
      · intro a ha hb hne y hy
        exact by_contra fun e =>
          obstruction he hn hx ij xi xj hy hz e zk hb ki hne (fun t => (ha t).elim) (fun t => (kj t).elim)
    have outside (a : ι) (ha : a ≠ i) (hb : a ≠ j) (y) (hy : y ∈ E) : y a = 0 :=
      by_contra fun e => h ⟨a,ha,hb,y,hy,e⟩
    by_cases li : limited i
    · exact ⟨j, fun _ => li, fun e => (e rfl).elim, fun a ha hb _ => outside a ha hb⟩
    unfold limited at li
    push Not at li
    obtain ⟨y,hy,yi,ne⟩ := li
    refine ⟨i,fun e => (e rfl).elim,?_,fun a ha hb _ => outside a ha hb⟩
    intro _ z hz zj
    exact by_contra fun e =>
      obstruction he hn hx ij xi xj hy hz yi zj ij ij.symm ij (fun _ => ne) (fun _ => e)
  obtain ⟨k,li,lj,out⟩ := pick
  let f (y : ↥E) := (decide (y.val i = 0), decide (y.val j = 0), y.val k)
  have inj : Function.Injective f := by
    intro y z eq
    simp only [f, Prod.mk.injEq] at eq
    have lim (a : ι) (h : a ≠ k → limited a)
        (t : y.val a = 0 ↔ z.val a = 0) : y.val a = z.val a := by
      by_cases e : a = k
      · subst a; exact eq.2.2
      by_cases hy : y.val a = 0
      · rw [hy, t.mp hy]
      exact (h e y.val y.property hy).symm.trans (h e z.val z.property (mt t.mpr hy))
    apply Subtype.ext
    funext a
    by_cases ai : a = i
    · subst a; exact lim i li (by simpa using (Bool.eq_iff_iff.mp eq.1))
    by_cases aj : a = j
    · subst a; exact lim j lj (by simpa using (Bool.eq_iff_iff.mp eq.2.1))
    by_cases ak : a = k
    · subst a; exact eq.2.2
    rw [out a ai aj ak y.val y.property, out a ai aj ak z.val z.property]
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at bound
  have hk : n k ≤ univ.sup n := le_sup (mem_univ k)
  omega

theorem count (he : Lower E) (hn : NoThree E) :
    E.card ≤ max (1 + ∑ i, (n i - 1)) (4 * univ.sup n) := by
  by_cases h : ∀ x ∈ E, ∀ i j, x i ≠ 0 → x j ≠ 0 → i = j
  · have hs : E ⊆ univ.image (starWord (n := n)) := by
      intro x hx
      obtain ⟨a,rfl⟩ := starWord_of_sparse x (h x hx)
      exact mem_image_of_mem _ (mem_univ _)
    have le := card_le_card hs
    rw [card_image_of_injective _ starWord_injective, card_univ, card_starIndex] at le
    exact le_max_of_le_left le
  push Not at h
  obtain ⟨x,hx,i,j,xi,xj,ij⟩ := h
  exact le_max_of_le_right (mixed_card he hn hx ij xi xj)

end CutWords

open CutWords
variable {ι K : Type} {n : ι → ℕ} [dec : DecidableEq ι] [Fintype ι] [Field K]

/-- A space of tensors with all flattenings of rank at most two.
No algebraic closure or irreducibility is needed. -/
theorem lowRank_bound (hn : ∀ i, 2 ≤ n i) (W : Submodule K (Arr n K)) (h : LowRank W) :
    Module.finrank K W ≤ max (1 + ∑ i, (n i - 1)) (4 * Finset.univ.sup n) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  let lo : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hdec : dec = lo.toDecidableEq := Subsingleton.elim _ _
  subst dec
  obtain ⟨F,eq,hf,hl⟩ := compress _ (noThree_leads W h)
  exact (finrank_le_card_leads W).trans (eq ▸ count hl hf)

end IrreducibleTensorCenters
