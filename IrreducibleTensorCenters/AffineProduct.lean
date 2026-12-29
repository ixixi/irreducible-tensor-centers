module

public import IrreducibleTensorCenters.AffineTangent

/-! # A cone of rank-one matrices in a three-axis block -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Finset

variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι] [Field K]

namespace Box

variable [∀ i, NeZero (n i)]

/-- Restrictions on the letters of a word. -/
def valid (B : ∀ i, Fin (n i) → Prop) (w : Word n) := ∀ i, B i (w i)

omit [Fintype ι] in
theorem split (B : ∀ i, Fin (n i) → Prop) (h : ∀ i, B i 0) (I : Finset ι)
    (a b : Word n) :
    valid B (splice I a b) ↔ valid B (splice I a 0) ∧ valid B (splice I 0 b) := by
  constructor
  · intro e
    constructor <;> intro i <;> by_cases hi : i ∈ I <;>
      first | simpa [splice,hi] using e i | simpa [splice,hi] using h i
  · rintro ⟨p,q⟩ i
    by_cases hi : i ∈ I
    · simpa [splice,hi] using p i
    · simpa [splice,hi] using q i

theorem binary_columns (B : ∀ i, Fin (n i) → Prop) (h : ∀ i, B i 0) (I : Finset ι)
    (k : ι) (v : Fin (n k)) (hv : ∀ b, B k b → b = 0 ∨ b = v)
    (hk : ∀ j ∉ I, j ≠ k → ∀ b, B j b → b = 0)
    (u : Arr n K) (hu : ∀ w, ¬valid B w → u w = 0) : (flat I u).rank ≤ 2 := by
  classical
  let Y (a : Word n) := u (splice I a 0)
  let Z (a : Word n) := - u (splice I a (Pi.single k v))
  let r (b : Word n) : K := if valid B (splice I 0 b) ∧ splice I 0 b k = 0 then 1 else 0
  let s (b : Word n) : K := if valid B (splice I 0 b) ∧ splice I 0 b k ≠ 0 then 1 else 0
  have e : flat I u = vecMulVec Y r - vecMulVec Z s := by
    ext a b
    by_cases hb : valid B (splice I 0 b)
    · by_cases hzero : splice I 0 b k = 0
      · have heq : splice I a b = splice I a 0 := by
          funext j
          by_cases hj : j ∈ I
          · simp [splice,hj]
          by_cases hjk : j = k
          · subst j; simpa [splice,hj] using hzero
          · simpa [splice,hj] using hk j hj hjk _ (hb j)
        simp [vecMulVec_apply,Y,r,s,hb,hzero,heq]
      · have heq : splice I a b = splice I a (Pi.single k v) := by
          funext j
          by_cases hj : j ∈ I
          · simp [splice,hj]
          by_cases hjk : j = k
          · subst j
            simpa [splice,hj] using (hv _ (hb k)).resolve_left hzero
          · simpa [splice,hj,hjk] using hk j hj hjk _ (hb j)
        simp [vecMulVec_apply,Z,r,s,hb,hzero,heq]
    · have hz := hu (splice I a b) (fun he => hb ((split B h I a b).mp he).2)
      simp [vecMulVec_apply,r,s,hb,hz]
  rw [e]
  exact two_terms _ _ _ _

end Box

namespace ProductCone

variable [∀ i, NeZero (n i)] (i j k : ι) (v : Fin (n j)) (w : Fin (n k))

def allowed (l : ι) (t : Fin (n l)) : Prop :=
  (l = i ∨ l = j ∨ l = k ∨ t = 0) ∧ (l = j → t = 0 ∨ t.val = v.val) ∧
    (l = k → t = 0 ∨ t.val = w.val)

open scoped Classical in
def point (p : (Fin (n i) → K) × (Fin (n j) × Fin (n k) → K)) (x : Word n) : K :=
  if Box.valid (allowed i j k v w) x then p.1 (x i) * p.2 (x j, x k) else 0

def family (K : Type) [Field K] : Set (Arr n K) :=
  point i j k v w '' (Set.univ ×ˢ Set.univ)

omit [DecidableEq ι] [Fintype ι] in
theorem irred [Infinite K] : Irred id (family i j k v w K) := by
  classical
  apply ((Irred.univ K (Fin (n i))).prod (Irred.univ K (Fin (n j) × Fin (n k)))).image
    (F := point i j k v w)
  intro x
  change PolyFn _ (fun p => point i j k v w p x)
  unfold point
  split
  · exact (PolyFn.var (Sum.inl (x i))).mul (PolyFn.var (Sum.inr (x j,x k)))
  · exact .const _

private theorem rank_of_main (I : Finset ι) (hi : i ∈ I)
    (X Y : Arr n K) (hX : X ∈ family i j k v w K) (hY : Y ∈ family i j k v w K) :
    (flat I (X-Y)).rank ≤ 2 := by
  classical
  let B := allowed i j k v w
  have hB (l) : B l 0 := by simp [B,allowed]
  obtain ⟨p,_,rfl⟩ := hX
  obtain ⟨q,_,rfl⟩ := hY
  have hz (x : Word n) (hx : ¬Box.valid B x) :
      (point i j k v w p - point i j k v w q) x = 0 := by
    simp [point, show ¬Box.valid (allowed i j k v w) x from hx]
  by_cases hj : j ∈ I
  · refine Box.binary_columns B hB I k w (fun b hb =>
      (hb.2.2 rfl).imp_right Fin.ext) ?_ _ hz
    intro l hl ne b hb
    exact (hb.1.resolve_left (fun e => hl (e.symm ▸ hi)) |>.resolve_left
      (fun e => hl (e.symm ▸ hj))).resolve_left ne
  by_cases hk : k ∈ I
  · refine Box.binary_columns B hB I j v (fun b hb =>
      (hb.2.1 rfl).imp_right Fin.ext) ?_ _ hz
    intro l hl ne b hb
    exact (hb.1.resolve_left (fun e => hl (e.symm ▸ hi)) |>.resolve_left ne).resolve_left
      (fun e => hl (e.symm ▸ hk))
  let A (p : (Fin (n i) → K) × (Fin (n j) × Fin (n k) → K)) (a : Word n) :=
    if Box.valid B (splice I a 0) then p.1 (a i) else 0
  let C (p : (Fin (n i) → K) × (Fin (n j) × Fin (n k) → K)) (b : Word n) :=
    if Box.valid B (splice I 0 b) then p.2 (b j,b k) else 0
  have factor (z) : flat I (point i j k v w z) = vecMulVec (A z) (C z) := by
    ext a b
    rw [flat_apply,vecMulVec_apply]
    change (if Box.valid B (splice I a b) then z.1 (splice I a b i) * z.2
      (splice I a b j,splice I a b k) else 0) = _
    rw [Box.split B hB]
    by_cases ha : Box.valid B (splice I a 0) <;> by_cases hb : Box.valid B (splice I 0 b) <;>
      simp only [A,C,ha,hb,splice,hi,hj,hk,ite_false,and_self,true_and,false_and,
        ite_eq_left, zero_mul, mul_zero]
  rw [flat_sub, factor, factor]
  exact two_terms _ _ _ _

theorem cond : ConditionB (family i j k v w K) := by
  intro X hX Y hY I
  by_cases hi : i ∈ I
  · exact rank_of_main i j k v w I hi X Y hX hY
  have eq : flat I (X-Y) = (flat Iᶜ (X-Y)).transpose := by
    ext a b
    change (X-Y) (splice I a b) = (X-Y) (splice Iᶜ b a)
    apply congrArg (X-Y)
    funext l; simp [splice,ite_not]
  rw [eq, rank_transpose]
  exact rank_of_main i j k v w Iᶜ (mem_compl.mpr hi) X Y hX hY

variable (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hv : v ≠ 0) (hw : w ≠ 0)
include ij ik jk hv hw

theorem lower : 4 * n i ≤ finrank K (diffSpan K (family i j k v w K)) := by
  classical
  let f (p : Bool × Bool × Fin (n i)) : Word n :=
    Function.update (Function.update (Pi.single i p.2.2) j (if p.1 then v else 0))
      k (if p.2.1 then w else 0)
  have fi (p) : f p i = p.2.2 := by simp [f,ij,ik]
  have fj (p) : f p j = (if p.1 then v else 0) := by simp [f,jk]
  have fk (p) : f p k = (if p.2.1 then w else 0) := by simp [f]
  have fo (p) (l) (a : l ≠ i) (b : l ≠ j) (c : l ≠ k) : f p l = 0 := by simp [f,a,b,c]
  have inj : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ e
    have h1 := congrFun e i
    have h2 := congrFun e j
    have h3 := congrFun e k
    simp only [fi,fj,fk] at h1 h2 h3
    cases a <;> cases a' <;> cases b <;> cases b' <;>
      simp_all only [Bool.false_eq_true,ite_true,ite_false,
        Ne.symm hv,Ne.symm hw]
  have h₀ : (0 : Arr n K) ∈ family i j k v w K := by
    refine ⟨(0,0),⟨Set.mem_univ _,Set.mem_univ _⟩,?_⟩
    funext x; simp [point]
  rw [show 4 * n i = Fintype.card (Bool × Bool × Fin (n i)) by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega]
  apply coordinate_lower h₀ f inj
  intro p
  have hf : Box.valid (allowed i j k v w) (f p) := by
    intro l
    refine ⟨?_,?_,?_⟩
    · by_cases a : l = i
      · exact .inl a
      by_cases b : l = j
      · exact .inr (.inl b)
      by_cases c : l = k
      · exact .inr (.inr (.inl c))
      exact .inr (.inr (.inr (fo p l a b c)))
    · intro e
      subst l
      rw [fj]; split <;> simp
    · intro e
      subst l
      rw [fk]; split <;> simp
  refine ⟨(Pi.single (f p i) 1,Pi.single (f p j,f p k) 1),⟨Set.mem_univ _,Set.mem_univ _⟩,?_⟩
  funext x
  by_cases e : x = f p
  · subst x; simp [point,hf]
  rw [Pi.single_eq_of_ne e]
  unfold point
  split <;> rename_i hx
  · by_cases ei : x i = f p i
    · have ne : (x j,x k) ≠ (f p j,f p k) := by
        intro a
        apply e
        funext l
        by_cases a1 : l = i
        · subst l; exact ei
        by_cases a2 : l = j
        · subst l; exact (Prod.mk.inj a).1
        by_cases a3 : l = k
        · subst l; exact (Prod.mk.inj a).2
        exact (((hx l).1.resolve_left a1 |>.resolve_left a2).resolve_left a3).trans
          (fo p l a1 a2 a3).symm
      simp [ne]
    · simp [ei]
  · rfl

omit ij ik in
theorem no_center [Infinite K] : ¬ ∃ D, IsCenter (family i j k v w K) D := by
  let a : Word n := Pi.single j v
  let b : Word n := Pi.single k w
  apply no_center_minor {j} 0 a 0 b
  intro t
  refine ⟨_, ⟨(fun _ => 1, fun p => if (p.1 = v) ↔ (p.2 = w) then 0 else t),
    ⟨Set.mem_univ _,Set.mem_univ _⟩,rfl⟩,?_⟩
  have h₀ : Box.valid (allowed i j k v w) 0 := by intro l; simp [allowed]
  have ha : Box.valid (allowed i j k v w) a := by
    intro l
    by_cases e : l = j
    · subst l; simp [allowed,a,jk]
    · simp [allowed,a,e]
  have hb : Box.valid (allowed i j k v w) b := by
    intro l
    by_cases e : l = k
    · subst l; simp [allowed,b,jk.symm]
    · simp [allowed,b,e]
  have sa : splice {j} a 0 = a := by
    funext l
    by_cases e : l = j
    · subst l; simp [splice]
    · simp [splice,e,a]
  have sb : splice {j} 0 b = b := by
    funext l
    by_cases e : l = j
    · subst l; simp [splice,b,jk]
    · simp [splice,e]
  have e1 : splice {j} a b j = v := by simp [splice,a]
  have e2 : splice {j} a b k = w := by simp [splice,b,jk.symm]
  have e3 : a j = v := by simp [a]
  have e4 : b k = w := by simp [b]
  have e5 : a k = 0 := by simp [a,jk.symm]
  have e6 : b j = 0 := by simp [b,jk]
  simp [point,h₀,ha,hb,e1,e2,e3,e4,e5,e6,sa,sb,Ne.symm hv,Ne.symm hw]

end ProductCone

theorem product_example (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    ∃ S : Set (Arr n K), Candidate S ∧ 4 * univ.sup n ≤ finrank K (diffSpan K S) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty n
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (univ.erase i).card from by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have ij := Ne.symm (mem_erase.mp hj).1
  have ik := Ne.symm (mem_erase.mp hk).1
  obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n j))
    (by rw [Fintype.card_fin]; exact hn j) 0
  obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n k))
    (by rw [Fintype.card_fin]; exact hn k) 0
  rw [eq]
  exact ⟨ProductCone.family i j k v w K, ⟨ProductCone.irred _ _ _ _ _, ProductCone.cond _ _ _ _ _,
    ProductCone.no_center _ _ _ _ _ jk hv hw⟩,ProductCone.lower _ _ _ _ _ ij ik jk hv hw⟩

end IrreducibleTensorCenters
