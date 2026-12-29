module

public import IrreducibleTensorCenters.AffineProduct
public import IrreducibleTensorCenters.MatrixFour
public import IrreducibleTensorCenters.Support

/-! # The normalized square in four binary factors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Two Finset
open scoped Kronecker

variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι] [Field K]

section RationalImage

variable {A σ τ : Type} {c : A → σ → K} {S : Set A} {F : A → τ → K}

private theorem clear {g : (τ → K) → K} (hg : PolyFn id g)
    (h : ∀ i, ∃ p q, PolyFn c p ∧ PolyFn c q ∧ ∀ x ∈ S, q x ≠ 0 ∧ p x = F x i * q x) :
    ∃ p q, PolyFn c p ∧ PolyFn c q ∧ ∀ x ∈ S, q x ≠ 0 ∧ p x = g (F x) * q x := by
  induction hg with
  | var i => exact h i
  | const d => exact ⟨_,_,.const d,.const 1,fun _ _ => ⟨one_ne_zero,(mul_one d).symm⟩⟩
  | add _ _ ih ik =>
    obtain ⟨p,q,hp,hq,he⟩ := ih
    obtain ⟨r,s,hr,hs,hf⟩ := ik
    refine ⟨_,_,(hp.mul hs).add (hr.mul hq),hq.mul hs,?_⟩
    intro x hx
    refine ⟨mul_ne_zero (he x hx).1 (hf x hx).1,?_⟩
    rw [(he x hx).2,(hf x hx).2]; ring
  | mul _ _ ih ik =>
    obtain ⟨p,q,hp,hq,he⟩ := ih
    obtain ⟨r,s,hr,hs,hf⟩ := ik
    refine ⟨_,_,hp.mul hr,hq.mul hs,?_⟩
    intro x hx
    refine ⟨mul_ne_zero (he x hx).1 (hf x hx).1,?_⟩
    rw [(he x hx).2,(hf x hx).2]; ring

theorem Irred.rational (hs : Irred c S)
    (h : ∀ i, ∃ p q, PolyFn c p ∧ PolyFn c q ∧ ∀ x ∈ S, q x ≠ 0 ∧ p x = F x i * q x) :
    Irred id (F '' S) := by
  refine ⟨hs.nonempty.image _,?_⟩
  rintro f g hf hg ⟨_,⟨x,hx,rfl⟩,hf'⟩ ⟨_,⟨y,hy,rfl⟩,hg'⟩
  obtain ⟨p,q,hp,_,he⟩ := clear hf h
  obtain ⟨r,s,hr,_,hk⟩ := clear hg h
  obtain ⟨z,hz,hp',hr'⟩ := hs.meet hp hr
    ⟨x,hx,by rw [(he x hx).2]; exact mul_ne_zero hf' (he x hx).1⟩
    ⟨y,hy,by rw [(hk y hy).2]; exact mul_ne_zero hg' (hk y hy).1⟩
  rw [(he z hz).2] at hp'
  rw [(hk z hz).2] at hr'
  exact ⟨_,⟨z,hz,rfl⟩,left_ne_zero_of_mul hp',left_ne_zero_of_mul hr'⟩

end RationalImage

namespace Binary

variable [∀ i, NeZero (n i)] (i j k l : ι)

def accept (r : ι) (v : Fin (n r)) : Prop :=
  v.val < 2 ∧ (r = i ∨ r = j ∨ r = k ∨ r = l ∨ v = 0)

def bit (r : ι) (a : Word n) : Fin 2 := if (a r).val = 0 then 0 else 1

open scoped Classical in
def point (P : M K) (x : Word n) : K :=
  if Box.valid (accept i j k l) x then
    square P (bit i x, bit j x) (bit k x, bit l x) else 0

def family (n : ι → ℕ) (K : Type) [Field K] [∀ i, NeZero (n i)] : Set (Arr n K) :=
  point i j k l '' {P | P.det ≠ 0}

omit [DecidableEq ι] [Fintype ι] in
theorem irred [Infinite K] : Irred id (family i j k l n K) := by
  classical
  let φ (P : M K) (a : Ix) := P a.1 a.2
  have h : Irred φ Set.univ := by
    let f (u : Ix → K) : M K := Matrix.of fun r s => u (r,s)
    have e : (Set.univ : Set (M K)) = f '' Set.univ := by
      ext P
      exact ⟨fun _ => ⟨φ P,Set.mem_univ _,rfl⟩,fun _ => Set.mem_univ _⟩
    rw [e]
    exact (Irred.univ K Ix).image (F := f) (fun a => .var a)
  have hp : PolyFn φ (fun P => P.det) := by
    simp only [det_fin_two]
    exact ((PolyFn.var (0,0)).mul (.var (1,1))).sub ((PolyFn.var (0,1)).mul (.var (1,0)))
  have ho := h.open_ne hp ⟨1,Set.mem_univ _,by simp⟩
  simp only [Set.mem_univ,true_and] at ho
  apply ho.rational (F := point i j k l)
  intro x
  by_cases hx : Box.valid (accept i j k l) x
  · refine ⟨_,_,(PolyFn.var (bit i x, bit j x)).mul (.var (bit k x,bit l x)),hp,?_⟩
    intro P hP
    change P.det ≠ 0 at hP
    refine ⟨hP,?_⟩
    simp [point,hx,square,φ]
    field_simp
  · refine ⟨_,_,.const 0,.const 1,?_⟩
    intro P _
    simp [point,hx]

omit [∀ i, NeZero (n i)] in
private theorem pad {m p : Type} [Fintype m] [Fintype p]
    (M : Matrix m p K) (L : Word n → m) (R : Word n → p)
    (f g : Word n → K) (X : Matrix (Word n) (Word n) K)
    (e : ∀ a b, X a b = f a * M (L a) (R b) * g b) : X.rank ≤ M.rank := by
  have eq : X = diagonal f * M.submatrix L R * diagonal g := by
    ext a b
    rw [mul_diagonal,diagonal_mul,submatrix_apply,e]
  rw [eq]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (M.rank_submatrix_le _ _))

private theorem balanced (I : Finset ι) (P R : M K)
    (M : Matrix Ix Ix K) (L G : Word n → Ix) (hr : M.rank ≤ 2)
    (e : ∀ a b, let x := splice I a b
      square P (bit i x,bit j x) (bit k x,bit l x) -
        square R (bit i x,bit j x) (bit k x,bit l x) = M (L a) (G b)) :
    (flat I (point i j k l P - point i j k l R : Arr n K)).rank ≤ 2 := by
  classical
  let B := accept (n := n) i j k l
  let c (a : Word n) : K := if Box.valid B a then 1 else 0
  refine le_trans (pad M L G (fun a => c (splice I a 0)) (fun b => c (splice I 0 b)) _ ?_) hr
  intro a b
  have hB (r) : B r 0 := by simp [B,accept]
  have eq := Box.split B hB I a b
  have he := e a b
  dsimp only at he
  unfold B at eq
  by_cases ha : Box.valid B (splice I a 0) <;> by_cases hb : Box.valid B (splice I 0 b) <;>
    unfold B at ha hb <;> simp only [flat_apply,Pi.sub_apply,point,eq,c,B,ha,hb,and_self,
      true_and,false_and,ite_true,ite_false,one_mul,mul_one,zero_mul,mul_zero,sub_zero,he]

private theorem unbalanced (hn : ∀ i, 2 ≤ n i) (I : Finset ι) (P R : M K) (a : ι)
    (hi : i ∈ I ∨ i = a) (hj : j ∈ I ∨ j = a) (hk : k ∈ I ∨ k = a) (hl : l ∈ I ∨ l = a) :
    (flat I (point i j k l P - point i j k l R : Arr n K)).rank ≤ 2 := by
  let B := accept (n := n) i j k l
  refine Box.binary_columns B (fun r => by simp [B,accept]) I a ⟨1,hn a⟩ ?_ ?_ _ ?_
  · intro b hb
    have h := hb.1
    by_cases he : b.val = 0
    · exact .inl (Fin.ext he)
    · exact .inr (Fin.ext (show b.val = 1 by omega))
  · intro r hr ha b hb
    rcases hb.2 with e|e|e|e|e
    · subst r; exact (ha (hi.resolve_left hr)).elim
    · subst r; exact (ha (hj.resolve_left hr)).elim
    · subst r; exact (ha (hk.resolve_left hr)).elim
    · subst r; exact (ha (hl.resolve_left hr)).elim
    · exact e
  · intro x hx
    unfold B at hx
    simp [point,hx]

theorem square_rank (P : M K) : (square P).rank ≤ 1 := by
  let u (a : Ix) := P a.1 a.2
  have e : square P = vecMulVec u (fun a => P.det⁻¹ * u a) := by
    ext a b; simp [vecMulVec_apply,square,u]; ring
  rw [e]
  apply rank_vecMulVec_le

private theorem ordinary (I : Finset ι) (P R : M K) (hi : i ∈ I) (hj : j ∈ I)
    (hk : k ∉ I) (hl : l ∉ I) :
    (flat I (point i j k l P - point i j k l R : Arr n K)).rank ≤ 2 := by
  apply balanced i j k l I P R (square P - square R)
    (fun x => (bit i x,bit j x)) (fun x => (bit k x,bit l x))
  · have le := Submodule.finrank_mono (mCols_sub_le (square P) (square R))
    have e := Submodule.finrank_sup_add_finrank_inf_eq (mCols (square P)) (mCols (square R))
    rw [finrank_mCols] at le
    rw [finrank_mCols,finrank_mCols] at e
    have := square_rank P
    have := square_rank R
    omega
  · intro a b; simp [bit,splice,hi,hj,hk,hl]

private theorem cross (I : Finset ι) (P R : M K) (hp : P.det ≠ 0) (hr : R.det ≠ 0)
    (hi : i ∈ I) (hj : j ∉ I) (hk : k ∈ I) (hl : l ∉ I) :
    (flat I (point i j k l P - point i j k l R : Arr n K)).rank ≤ 2 := by
  apply balanced i j k l I P R _ (fun x => (bit i x,bit k x)) (fun x => (bit j x,bit l x))
    (det_example hp hr)
  intro a b
  simp [bit,splice,hi,hj,hk,hl,square]
  ring

private theorem crossed (I : Finset ι) (P R : M K) (hp : P.det ≠ 0) (hr : R.det ≠ 0)
    (hi : i ∈ I) (hj : j ∉ I) (hk : k ∉ I) (hl : l ∈ I) :
    (flat I (point i j k l P - point i j k l R : Arr n K)).rank ≤ 2 := by
  apply balanced i j k l I P R _ (fun x => (bit i x,bit l x)) (fun x => (bit j x,bit k x))
    (det_example_transpose hp hr)
  intro a b
  simp [bit,splice,hi,hj,hk,hl,square]
  ring

private theorem one_side (hn : ∀ i, 2 ≤ n i) (I : Finset ι) (P R : M K)
    (hp : P.det ≠ 0) (hr : R.det ≠ 0) (hi : i ∈ I) :
    (flat I (point i j k l P - point i j k l R : Arr n K)).rank ≤ 2 := by
  by_cases hj : j ∈ I
  · by_cases hk : k ∈ I
    · exact unbalanced i j k l hn I P R l (.inl hi) (.inl hj) (.inl hk) (.inr rfl)
    by_cases hl : l ∈ I
    · exact unbalanced i j k l hn I P R k (.inl hi) (.inl hj) (.inr rfl) (.inl hl)
    exact ordinary i j k l I P R hi hj hk hl
  by_cases hk : k ∈ I
  · by_cases hl : l ∈ I
    · exact unbalanced i j k l hn I P R j (.inl hi) (.inr rfl) (.inl hk) (.inl hl)
    exact cross i j k l I P R hp hr hi hj hk hl
  by_cases hl : l ∈ I
  · exact crossed i j k l I P R hp hr hi hj hk hl
  rw [← rank_transpose, ← flat_compl]
  exact unbalanced i j k l hn Iᶜ P R i (.inr rfl) (.inl (mem_compl.mpr hj))
    (.inl (mem_compl.mpr hk)) (.inl (mem_compl.mpr hl))

theorem cond (hn : ∀ i, 2 ≤ n i) : ConditionB (family i j k l n K) := by
  rintro _ ⟨P,hp,rfl⟩ _ ⟨R,hr,rfl⟩ I
  by_cases hi : i ∈ I
  · exact one_side i j k l hn I P R hp hr hi
  rw [← rank_transpose, ← flat_compl]
  exact one_side i j k l hn Iᶜ P R hp hr (mem_compl.mpr hi)

end Binary
end IrreducibleTensorCenters
