module

public import IrreducibleTensorCenters.AffineLow
public import IrreducibleTensorCenters.Geometry
public import IrreducibleTensorCenters.MatrixUnique
import Mathlib.Tactic.LinearCombination

/-! # A tangent space realizing the first candidate -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open CutWords Matrix Module

variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι] [Field K]

def Candidate (S : Set (Arr n K)) : Prop :=
  Irred id S ∧ ConditionB S ∧ ¬ ∃ D, IsCenter S D

theorem two_terms {m p : Type} [Fintype m] [Fintype p]
    (a c : m → K) (b d : p → K) :
    (vecMulVec a b - vecMulVec c d).rank ≤ 2 := by
  have h := Submodule.finrank_mono (mCols_sub_le (vecMulVec a b) (vecMulVec c d))
  have h' := Submodule.finrank_sup_add_finrank_inf_eq (mCols (vecMulVec a b)) (mCols (vecMulVec c d))
  rw [finrank_mCols] at h
  rw [finrank_mCols, finrank_mCols] at h'
  have := rank_vecMulVec_le a b
  have := rank_vecMulVec_le c d
  omega

omit [DecidableEq ι] in
theorem coordinate_lower {α : Type} [Fintype α] {S : Set (Arr n K)}
    (h₀ : 0 ∈ S) (f : α → Word n) (hf : Function.Injective f)
    (h : ∀ a, Pi.single (f a) 1 ∈ S) : Fintype.card α ≤ finrank K (diffSpan K S) := by
  have hi := (Pi.linearIndependent_single_one (Word n) K).comp f hf
  rw [← finrank_span_eq_card hi]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  simpa using sub_mem_diffSpan K (h a) h₀

/-- A moving invertible minor along a line rules out a center. -/
theorem no_center_minor [Infinite K] {S : Set (Arr n K)}
    (I : Finset ι) (a b c d : Word n)
    (h : ∀ t : K, ∃ u ∈ S, flat I u a c = 0 ∧ flat I u b d = 0 ∧
      flat I u a d = t ∧ flat I u b c = t) :
    ¬ ∃ D, IsCenter S D := by
  classical
  rintro ⟨D,hD⟩
  let M := flat I D
  have eq (t : K) : (0 - M a c) * (0 - M b d) - (t - M a d) * (t - M b c) = 0 := by
    obtain ⟨u,hu,p,q,r,s⟩ := h t
    have hz : ((flat I (u - D)).submatrix (![a,b] : Fin 2 → _) (![c,d] : Fin 2 → _)).det = 0 := (rank_le_iff_minors _ 1).mp (hD u hu I) ![a,b] ![c,d]
    simp only [det_fin_two, submatrix_apply, flat_sub, Matrix.sub_apply] at hz
    change (flat I u a c - M a c) * (flat I u b d - M b d) -
      (flat I u a d - M a d) * (flat I u b c - M b c) = 0 at hz
    rwa [p,q,r,s] at hz
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  apply mul_ne_zero ht.1 (sub_ne_zero.mpr ht.2)
  linear_combination t * eq 1 - eq t + (1-t) * eq 0

namespace Tangent
variable [∀ i, NeZero (n i)]

def Sparse (w : Word n) : Prop := ∀ i j, w i ≠ 0 → w j ≠ 0 → i = j

def family (n : ι → ℕ) (K : Type) [Field K] [∀ i, NeZero (n i)] : Set (Arr n K) :=
  {u | ∀ w, ¬ Sparse w → u w = 0}

omit [DecidableEq ι] [Fintype ι] in
theorem irred [Infinite K] : Irred id (family n K) := by
  classical
  let f (u : Arr n K) (w : Word n) := if Sparse w then u w else 0
  have e : family n K = f '' Set.univ := by
    ext u
    constructor
    · intro hu
      refine ⟨u,Set.mem_univ _,?_⟩
      funext w
      by_cases h : Sparse w
      · simp [f,h]
      · simp [f,h,hu w h]
    · rintro ⟨x,_,rfl⟩ w hw
      simp [f,hw]
  rw [e]
  apply (Irred.univ K (Word n)).image (F := f)
  intro w
  by_cases h : Sparse w
  · simpa [f,h] using (PolyFn.var (coord := (id : Arr n K → Arr n K)) w)
  · simpa [f,h] using (PolyFn.const (coord := (id : Arr n K → Arr n K)) 0)

theorem rank {u : Arr n K} (hu : u ∈ family n K) (I : Finset ι) : (flat I u).rank ≤ 2 := by
  classical
  let R (a : Word n) := ∀ i ∈ I, a i = 0
  let C (b : Word n) := ∀ j ∉ I, b j = 0
  let A (a : Word n) := u (splice I a 0)
  let B (b : Word n) : K := if C b then 1 else 0
  let D (a : Word n) : K := if R a then 1 else 0
  let E (b : Word n) := if C b then 0 else - u (splice I 0 b)
  have eq : flat I u = vecMulVec A B - vecMulVec D E := by
    ext a b
    by_cases hc : C b
    · have e : splice I a b = splice I a 0 := by
        funext j
        by_cases hj : j ∈ I
        · simp [splice,hj]
        · simp [splice,hj,hc j hj]
      simp [vecMulVec_apply,A,B,E,hc,e]
    by_cases hr : R a
    · have e : splice I a b = splice I 0 b := by
        funext i
        by_cases hi : i ∈ I
        · simp [splice,hi,hr i hi]
        · simp [splice,hi]
      simp [vecMulVec_apply,A,B,D,E,hc,hr,e]
    have hn : ¬ Sparse (splice I a b) := by
      intro hs
      unfold R at hr
      unfold C at hc
      push Not at hr hc
      obtain ⟨i,hi,ha⟩ := hr
      obtain ⟨j,hj,hb⟩ := hc
      have e := hs i j (by simpa [splice,hi] using ha) (by simpa [splice,hj] using hb)
      exact hj (e ▸ hi)
    simp [vecMulVec_apply,D,B,hc,hr,hu _ hn]
  rw [eq]
  exact two_terms _ _ _ _

theorem cond : ConditionB (family n K) := by
  intro u hu v hv
  apply rank
  intro w hw
  simp [hu w hw, hv w hw]

omit [DecidableEq ι] in
theorem single_mem {x : Word n} (hx : Sparse x) (t : K) :
    Pi.single x t ∈ family n K := by
  intro w hw
  have ne : w ≠ x := fun e => hw (e.symm ▸ hx)
  exact Pi.single_eq_of_ne ne _

omit [Fintype ι] in
theorem sparse_single (i : ι) (v : Fin (n i)) : Sparse (n := n) (Pi.single i v) := by
  intro j k hj hk
  by_cases e : j = i
  · subst j
    exact by_contra fun e' => hk (Pi.single_eq_of_ne (M := fun l => Fin (n l)) (Ne.symm e') v)
  exact (hj (Pi.single_eq_of_ne (M := fun l => Fin (n l)) e v)).elim

theorem lower : 1 + ∑ i, (n i - 1) ≤ finrank K (diffSpan K (family n K)) := by
  rw [← card_starIndex]
  apply coordinate_lower (S := family n K) (fun _ _ => rfl) starWord starWord_injective
  rintro (_|⟨i,v⟩)
  · exact single_mem (fun _ _ h => (h rfl).elim) _
  · exact single_mem (sparse_single (n := n) i v.val) _

theorem no_center [Infinite K] (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) :
    ¬ ∃ D, IsCenter (family n K) D := by
  obtain ⟨i,_,j,_,_,_,ij,_,_⟩ := Finset.two_lt_card.mp
    (show 2 < (Finset.univ : Finset ι).card by rw [Finset.card_univ]; exact hd)
  obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n i))
    (by rw [Fintype.card_fin]; exact hn i) 0
  obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n j))
    (by rw [Fintype.card_fin]; exact hn j) 0
  let a : Word n := Pi.single i v
  let b : Word n := Pi.single j w
  have a0 : a ≠ 0 := fun e => hv (by simpa [a] using congrFun e i)
  have b0 : b ≠ 0 := fun e => hw (by simpa [b] using congrFun e j)
  have ab : a ≠ b := fun e => hv (by simpa [a,b,Pi.single_eq_of_ne ij] using congrFun e i)
  have sa : splice {i} a 0 = a := by
    funext k
    by_cases e : k = i
    · subst k; simp [splice]
    · simp [splice,e,a]
  have sb : splice {i} 0 b = b := by
    funext k
    by_cases e : k = i
    · subst k; simp [splice,b,ij]
    · simp [splice,e]
  have s1 : splice {i} a b ≠ a := fun e =>
    hw (by simpa [splice,a,b,ij.symm] using congrFun e j)
  have s2 : splice {i} a b ≠ b := fun e =>
    hv (by simpa [splice,a,b,ij] using congrFun e i)
  apply no_center_minor {i} 0 a 0 b
  intro t
  refine ⟨Pi.single a t + Pi.single b t,?_,?_⟩
  · intro x hx
    rw [Pi.add_apply, single_mem (sparse_single (n := n) i v) t x hx,
      single_mem (sparse_single (n := n) j w) t x hx, add_zero]
  · simp [sa,sb,Ne.symm a0,Ne.symm b0,s1,s2,ab,Ne.symm ab]

end Tangent

/-- The star of one-axis variations attains the first candidate. -/
theorem tangent_example (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    ∃ S : Set (Arr n K), Candidate S ∧ 1 + ∑ i, (n i - 1) ≤ finrank K (diffSpan K S) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  exact ⟨Tangent.family n K, ⟨Tangent.irred,Tangent.cond,Tangent.no_center hd hn⟩,Tangent.lower⟩

end IrreducibleTensorCenters
