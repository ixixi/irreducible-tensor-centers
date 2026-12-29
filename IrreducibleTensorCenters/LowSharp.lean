module

public import IrreducibleTensorCenters.AffineLow
public import IrreducibleTensorCenters.LeadCount

/-! # A sharp bound for spaces with every cut of rank at most two -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Module

variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [Field K]

def lowCap (n : ι → ℕ) : ℕ := max (1 + ∑ i, (n i - 1)) (max (2 * univ.sup n) 8)

namespace CutWords
variable [DecidableEq ι] [∀ i, NeZero (n i)] {E : Finset (Word n)}

private def BinaryAt (E : Finset (Word n)) (i : ι) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x i ≠ 0 → y i ≠ 0 → x i = y i

omit [Fintype ι] [DecidableEq ι] in
private theorem BinaryAt.eq {i : ι} (hi : BinaryAt E i) {x y : Word n} (hx : x ∈ E)
    (hy : y ∈ E) (e : decide (x i = 0) = decide (y i = 0)) : x i = y i := by
  have he : x i = 0 ↔ y i = 0 := by simpa using Bool.eq_iff_iff.mp e
  by_cases h : x i = 0
  · rw [h, he.mp h]
  exact hi x hx y hy h (mt he.mpr h)

private theorem binary_of_third (he : Lower E) (hn : NoThree E)
    {x z : Word n} (hx : x ∈ E) (hz : z ∈ E) {i j k : ι}
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (xi : x i ≠ 0) (xj : x j ≠ 0)
    (zk : z k ≠ 0) : BinaryAt E i := by
  have eq (y) (hy : y ∈ E) (yi : y i ≠ 0) : x i = y i :=
    by_contra fun e => obstruction he hn hx ij xi xj hy hz yi zk ij ki ki.symm
      (fun _ => e) (fun h => (kj h).elim)
  exact fun y hy w hw yi wi => (eq _ hy yi).symm.trans (eq _ hw wi)

omit [DecidableEq ι] in
private theorem two_axes {i j : ι} (hj : BinaryAt E j)
    (out : ∀ a, a ≠ i → a ≠ j → ∀ y ∈ E, y a = 0) : E.card ≤ 2 * univ.sup n := by
  let f (x : ↥E) := (x.val i,decide (x.val j = 0))
  have inj : Function.Injective f := by
    intro x y h
    have eq := Prod.mk.inj h
    apply Subtype.ext
    funext a
    by_cases ai : a = i
    · subst a; exact eq.1
    by_cases aj : a = j
    · subst a; exact hj.eq x.property y.property eq.2
    rw [out a ai aj _ x.property,out a ai aj _ y.property]
  have le := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at le
  have : n i ≤ univ.sup n := le_sup (mem_univ i)
  omega

theorem mixed_sharp (he : Lower E) (hn : NoThree E) {x : Word n} (hx : x ∈ E)
    {i j : ι} (ij : i ≠ j) (xi : x i ≠ 0) (xj : x j ≠ 0) :
    E.card ≤ max (2 * univ.sup n) 8 := by
  classical
  by_cases h : ∃ k, k ≠ i ∧ k ≠ j ∧ ∃ z ∈ E, z k ≠ 0
  · obtain ⟨k,ki,kj,z,hz,zk⟩ := h
    have bi := binary_of_third he hn hx hz ij ki kj xi xj zk
    have bj := binary_of_third he hn hx hz ij.symm kj ki xj xi zk
    have out (a : ι) (ha : a ≠ i) (hb : a ≠ j) (hne : a ≠ k) (y) (hy : y ∈ E) :
        y a = 0 :=
      by_contra fun e => obstruction he hn hx ij xi xj hy hz e zk hb ki hne
        (fun t => (ha t).elim) (fun t => (kj t).elim)
    let bits (u : Word n) := (decide (u i = 0),decide (u j = 0))
    have ext {u v : Word n} (hu : u ∈ E) (hv : v ∈ E) (e : bits u = bits v)
        (ek : u k = v k) : u = v := by
      funext a
      by_cases ai : a = i
      · subst a; exact bi.eq hu hv (Prod.mk.inj e).1
      by_cases aj : a = j
      · subst a; exact bj.eq hu hv (Prod.mk.inj e).2
      by_cases ak : a = k
      · subst a; exact ek
      rw [out a ai aj ak _ hu,out a ai aj ak _ hv]
    by_cases bk : BinaryAt E k
    · let f (u : ↥E) := (bits u.val,decide (u.val k = 0))
      have inj : Function.Injective f := fun u v e => Subtype.ext
        (ext u.property v.property (Prod.mk.inj e).1
          (bk.eq u.property v.property (Prod.mk.inj e).2))
      exact le_max_of_le_right (by simpa [Fintype.card_prod] using Fintype.card_le_of_injective f inj)
    let A := E.filter (fun u => u k = 0)
    let B := E.filter (fun u => u k ≠ 0)
    have ha : A.card ≤ 4 := by
      let f (u : ↥A) := bits u.val
      have inj : Function.Injective f := by
        intro u v e
        obtain ⟨hu,uk⟩ := mem_filter.mp u.property
        obtain ⟨hv,vk⟩ := mem_filter.mp v.property
        exact Subtype.ext (ext hu hv e (uk.trans vk.symm))
      simpa [Fintype.card_prod] using Fintype.card_le_of_injective f inj
    have hb : B.card ≤ n k := by
      have zero (u : ↥B) : bits u.val = (true,true) := by
        obtain ⟨hu,uk⟩ := mem_filter.mp u.property
        have hi : u.val i = 0 := by_contra fun e =>
          bk (binary_of_third he hn hu hx ki kj.symm ij.symm uk e xj)
        have hj : u.val j = 0 := by_contra fun e =>
          bk (binary_of_third he hn hu hx kj ki.symm ij uk e xi)
        simp [bits,hi,hj]
      let f (u : ↥B) := u.val k
      have inj : Function.Injective f := fun u v e =>
        Subtype.ext (ext (mem_filter.mp u.property).1 (mem_filter.mp v.property).1
          ((zero u).trans (zero v).symm) e)
      simpa using Fintype.card_le_of_injective f inj
    have hsum : A.card + B.card = E.card := card_filter_add_card_filter_not (fun u : Word n => u k = 0)
    have : n k ≤ univ.sup n := le_sup (mem_univ k)
    omega
  have out (a : ι) (ha : a ≠ i) (hb : a ≠ j) (y) (hy : y ∈ E) : y a = 0 :=
    by_contra fun e => h ⟨a,ha,hb,y,hy,e⟩
  apply le_max_of_le_left
  by_cases bi : ∀ y ∈ E, y i ≠ 0 → x i = y i
  · exact two_axes (i := j) (j := i)
      (fun y hy z hz a b => (bi _ hy a).symm.trans (bi _ hz b)) (fun a aj ai => out a ai aj)
  push Not at bi
  obtain ⟨y,hy,yi,ne⟩ := bi
  have bj (z) (hz : z ∈ E) (zj : z j ≠ 0) : x j = z j := by_contra fun e =>
    obstruction he hn hx ij xi xj hy hz yi zj ij ij.symm ij (fun _ => ne) (fun _ => e)
  exact two_axes (fun y hy z hz a b => (bj _ hy a).symm.trans (bj _ hz b)) out

def Near (c x : Word n) := ∀ i j, x i ≠ c i → x j ≠ c j → i = j

theorem lower_near (he : Lower E) (hn : NoThree E) (hh : max (2 * univ.sup n) 8 < E.card) :
    ∀ x ∈ E, Near 0 x := by
  intro x hx i j hi hj
  exact by_contra fun ij => (not_le_of_gt hh) (mixed_sharp he hn hx ij hi hj)

theorem count_sharp (he : Lower E) (hn : NoThree E) : E.card ≤ lowCap n := by
  by_cases h : E.card ≤ max (2 * univ.sup n) 8
  · exact le_max_of_le_right h
  have hs : E ⊆ univ.image (starWord (n := n)) := by
    intro x hx
    obtain ⟨a,rfl⟩ := starWord_of_sparse x (lower_near he hn (lt_of_not_ge h) x hx)
    exact mem_image_of_mem _ (mem_univ _)
  have le := card_le_card hs
  rw [card_image_of_injective _ starWord_injective, card_univ, card_starIndex] at le
  exact le_max_of_le_left le

end CutWords
open CutWords
variable [dec : DecidableEq ι]

theorem lowRank_sharp (_hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (W : Submodule K (Arr n K)) (h : LowRank W) : finrank K W ≤ lowCap n := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  let lo : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hdec : dec = lo.toDecidableEq := Subsingleton.elim _ _
  subst dec
  obtain ⟨F,eq,hf,hl⟩ := compress _ (noThree_leads W h)
  exact (finrank_le_card_leads W).trans (eq ▸ count_sharp hl hf)

end IrreducibleTensorCenters
