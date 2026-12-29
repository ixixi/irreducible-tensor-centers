module

public import IrreducibleTensorCenters.AffineTangent
public import IrreducibleTensorCenters.LowSharp
import Mathlib.Tactic.Ring

/-! # Tangent spaces to the Segre cone in product coordinates -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Finset Module Submodule Matrix Function
variable {ι K : Type} {n : ι → ℕ} [Field K] [Fintype ι] [DecidableEq ι]

namespace Tangent

abbrev Factors (n : ι → ℕ) (K : Type) := ∀ i, Fin (n i) → K
abbrev Letter (c : Word n) := Σ i, {p : Fin (n i) // p ≠ c i}

def atLetter (c : Word n) (q : Letter c) : Word n := update c q.1 q.2.val

def product (v : Factors n K) (x : Word n) : K := ∏ i, v i (x i)

def part (c : Word n) (I : Finset ι) (x : Word n) := splice I x c

def places (c x : Word n) : Finset ι := univ.filter fun i => x i ≠ c i

omit [DecidableEq ι] in
@[simp] theorem mem_places {c x : Word n} {i : ι} :
    i ∈ places c x ↔ x i ≠ c i := by simp [places]

omit [Fintype ι] in
@[simp] theorem part_eq (c x : Word n) (I : Finset ι) (i : ι) :
    part c I x i = if i ∈ I then x i else c i := rfl

theorem part_compl (c x : Word n) (I : Finset ι) : part c Iᶜ x = splice I c x := by
  funext i; simp [part,splice,ite_not]

omit [Fintype ι] in
theorem part_single (c x : Word n) (i : ι) : part c {i} x = update c i (x i) := by
  funext j
  by_cases e : j = i
  · subst j; simp
  · simp [e]

theorem part_lt {c x : Word n} {i : ι} (I : Finset ι)
    (hi : i ∉ I) (hx : x i ≠ c i) : (places c (part c I x)).card < (places c x).card := by
  apply card_lt_card
  constructor
  · intro j hj
    by_cases h : j ∈ I
    · simpa [h] using hj
    · simp [h] at hj
  · intro h
    have := h (mem_places.mpr hx)
    simp [hi] at this

theorem product_part (v : Factors n K) {c : Word n} (hv : ∀ i, v i (c i) = 1)
    (I : Finset ι) (x : Word n) : product v (part c I x) = ∏ i ∈ I, v i (x i) := by
  unfold product
  rw [← prod_mul_prod_compl I]
  have : ∏ i ∈ Iᶜ, v i (part c I x i) = 1 :=
    prod_eq_one fun i hi => by simp [mem_compl.mp hi,hv]
  rw [this,mul_one]
  exact prod_congr rfl (fun i hi => by simp [hi])

theorem product_split (v : Factors n K) {c : Word n} (hv : ∀ i, v i (c i) = 1)
    (I : Finset ι) (x : Word n) :
    product v x = product v (part c I x) * product v (part c Iᶜ x) := by
  rw [product_part v hv,product_part v hv,prod_mul_prod_compl]; rfl

theorem product_update (v : Factors n K) {c : Word n} (hv : ∀ i, v i (c i) = 1)
    (i : ι) (p : Fin (n i)) : product v (update c i p) = v i p := by
  unfold product
  rw [prod_eq_single i (fun j _ hj => by simp [hj,hv]) (by simp),update_self]

/-- Pure tensors with at most one factor varied, and their span. -/
def space (v : Factors n K) : Submodule K (Arr n K) :=
  span K {w | ∃ u : Factors n K, w = product u ∧
    (∀ i j, u i ≠ v i → u j ≠ v j → i = j)}

theorem split {v : Factors n K} {c : Word n} (hv : ∀ i, v i (c i) = 1)
    {w : Arr n K} (hw : w ∈ space v) (I : Finset ι) (x : Word n) :
    w x = product v (part c I x) * w (part c Iᶜ x) + product v (part c Iᶜ x) * w (part c I x)
      - product v (part c I x) * product v (part c Iᶜ x) * w c := by
  induction hw using span_induction with
  | zero => simp
  | add _ _ _ _ h k => simp only [Pi.add_apply,h,k]; ring
  | smul _ _ _ h => simp only [Pi.smul_apply,smul_eq_mul,h]; ring
  | mem w hw =>
    obtain ⟨u,rfl,hu⟩ := hw
    have side (J : Finset ι) (hj : ∀ i ∈ J, u i = v i) :
        product u x = product v (part c J x) * product u (part c Jᶜ x) ∧
        product u (part c J x) = product v (part c J x) * product u c := by
      constructor <;> unfold product <;> rw [← prod_mul_distrib] <;>
        apply prod_congr rfl <;> intro i _ <;> by_cases e : i ∈ J <;>
        simp [e,hv,show i ∈ J → u i = v i from hj i]
    by_cases a : ∀ i ∈ I, u i = v i
    · rw [(side I a).1,(side I a).2]; ring
    push Not at a
    obtain ⟨j,hj,hj'⟩ := a
    have b := side Iᶜ (fun i hi => by_contra fun e =>
      mem_compl.mp hi ((hu i j e hj').symm ▸ hj))
    rw [compl_compl] at b
    rw [b.1,b.2]; ring

theorem low {v : Factors n K} {c : Word n} (hv : ∀ i, v i (c i) = 1) :
    LowRank (space v) := by
  intro w hw I
  let A := fun x => product v (part c I x)
  let B := fun y => product v (part c Iᶜ y)
  have he : flat I w =
      vecMulVec A (fun y => w (part c Iᶜ y)) -
      vecMulVec (fun x => A x * w c - w (part c I x)) B := by
    ext x y
    have e := split hv hw I (splice I x y)
    have p : part c I (splice I x y) = part c I x := by
      funext i; by_cases hi : i ∈ I <;> simp [splice,hi]
    have q : part c Iᶜ (splice I x y) = part c Iᶜ y := by
      funext i; by_cases hi : i ∈ I <;> simp [splice,hi]
    rw [p,q] at e
    rw [flat_apply,e,Matrix.sub_apply,vecMulVec_apply,vecMulVec_apply]; unfold A B; ring
  rw [he]
  exact two_terms _ _ _ _

/-- Coordinates of the central word and all one-letter changes. -/
def chart (c : Word n) (W : Submodule K (Arr n K)) :
    W →ₗ[K] (Option (Letter c) → K) where
  toFun w p := w.val (p.elim c (atLetter c))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem extend {v : Factors n K} {c : Word n} (hv : ∀ i, v i (c i) = 1) :
    Surjective (chart c (space v)) := by
  classical
  intro f
  let g (q : Letter c) (i : ι) (p : Fin (n i)) :=
    if i = q.1 then (if p = c i then 0 else if update c i p = atLetter c q then 1 else 0)
    else v i p
  have hg (q : Letter c) : product (g q) ∈ space v := by
    refine subset_span ⟨g q,rfl,?_⟩
    have h (i) (e : g q i ≠ v i) : i = q.1 :=
      by_contra fun ne => e (by simp [g,ne])
    exact fun i j a b => (h _ a).trans (h _ b).symm
  have h0 : product v ∈ space v := subset_span ⟨v,rfl,fun _ _ h _ => (h rfl).elim⟩
  have base (q : Letter c) : product (g q) c = 0 :=
    prod_eq_zero (mem_univ q.1) (by simp [g])
  have h (q r : Letter c) : product (g q) (atLetter c r) = if q = r then 1 else 0 := by
    rcases q with ⟨i,p,hp⟩
    rcases r with ⟨j,t,ht⟩
    by_cases e : i = j
    · subst j
      unfold product
      rw [prod_eq_single i (fun l _ hl => by simp [g,hl,atLetter,hv]) (by simp)]
      by_cases h : p = t
      · subst t; simp [g,atLetter,hp]
      · have hu : update c i t ≠ update c i p := fun e =>
          h (by simpa using congrFun e.symm i)
        simp [g,atLetter,ht,hu,h]
    · unfold product; rw [prod_eq_zero (mem_univ i) (by simp [g,atLetter,e])]
      simp [e]
  let z := f none • product v + ∑ q, (f (some q) - f none * product v (atLetter c q)) • product (g q)
  refine ⟨⟨z, add_mem (smul_mem _ _ h0) (Submodule.sum_mem _ (fun q _ => smul_mem _ _ (hg q)))⟩,?_⟩
  funext p
  cases p with
  | none =>
    change z c = f none
    simp [z,Finset.sum_apply,base,show product v c = 1 from prod_eq_one (fun i _ => hv i)]
  | some r =>
    change z (atLetter c r) = f (some r)
    simp [z,Finset.sum_apply,h]

theorem determine {v : Factors n K} {c : Word n} (hv : ∀ i, v i (c i) = 1)
    {w u : Arr n K} (hu : u ∈ space v) (h0 : w c = u c)
    (hs : ∀ q : Letter c, w (atLetter c q) = u (atLetter c q))
    (hd : ∀ x, ∀ i j : ι, i ≠ j → ∃ I : Finset ι, i ∈ I ∧ j ∉ I ∧
      w x = product v (part c I x) * w (part c Iᶜ x) + product v (part c Iᶜ x) * w (part c I x)
        - product v (part c I x) * product v (part c Iᶜ x) * w c) :
    w = u := by
  funext x
  induction h : (places c x).card using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h1 : ∃ i, x i ≠ c i
    · obtain ⟨i,hi⟩ := h1
      by_cases h2 : ∃ j, i ≠ j ∧ x j ≠ c j
      · obtain ⟨j,ij,hj⟩ := h2
        obtain ⟨I,hI,hJ,e⟩ := hd x i j ij
        have a := ih _ ((part_lt I hJ hj).trans_eq h) _ rfl
        have b := ih _ ((part_lt Iᶜ (by simpa using hI) hi).trans_eq h) _ rfl
        rw [e,a,b,h0]
        exact (split hv hu I x).symm
      · have ex : x = atLetter c ⟨i,x i,hi⟩ := by
          funext j
          by_cases e : j = i
          · subst j; simp [atLetter]
          · have : x j = c j := by_contra fun a => h2 ⟨j,Ne.symm e,a⟩
            simp [this,atLetter,e]
        exact ex.symm ▸ hs ⟨i,x i,hi⟩
    · have : x = c := funext fun i => by_contra fun a => h1 ⟨i,a⟩
      rw [this,h0]

theorem space_finrank {v : Factors n K} {c : Word n} (hv : ∀ i, v i (c i) = 1) :
    finrank K (space v) = 1 + ∑ i, (n i - 1) := by
  have inj : Injective (chart c (space v)) := by
    intro x y h
    refine Subtype.ext (determine hv y.property (congrFun h none)
      (fun q => congrFun h (some q)) ?_)
    intro u i j ij
    exact ⟨{i}, by simp, by simp [ij.symm], split hv x.property _ _⟩
  have e := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    (LinearMap.finrank_le_finrank_of_surjective (extend hv))
  rw [e,finrank_pi,Fintype.card_option,Fintype.card_sigma,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_subtype_compl (fun p : Fin (n i) => p = c i), Fintype.card_fin]
  simp

end Tangent
open Tangent

/-- A tangent space with the base factors normalized at a nonzero coordinate. -/
def IsTangent (W : Submodule K (Arr n K)) : Prop :=
  ∃ c : Word n, ∃ v : Factors n K, (∀ i, v i (c i) = 1) ∧ W = space v

theorem IsTangent.lowRank {W : Submodule K (Arr n K)} (h : IsTangent W) : LowRank W := by
  obtain ⟨c,v,hv,rfl⟩ := h
  exact low hv

omit [DecidableEq ι] in
theorem IsTangent.finrank_eq {W : Submodule K (Arr n K)} (h : IsTangent W) :
    finrank K W = 1 + ∑ i, (n i - 1) := by
  classical
  obtain ⟨c,v,hv,rfl⟩ := h
  exact space_finrank hv

end IrreducibleTensorCenters
