module

public import IrreducibleTensorCenters.TangentFrame
public import IrreducibleTensorCenters.LowSpace
public import IrreducibleTensorCenters.MatrixFamily
public import IrreducibleTensorCenters.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The compression equation for a single balanced cut -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.Tangent

open Finset Function Module Submodule Matrix
variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [DecidableEq ι] [Field K]
variable {c : Word n} {W : Submodule K (Arr n K)} {P : Finset (Letter c)}
variable {I : Finset ι}

def Inside (c : Word n) (I : Finset ι) (x : Word n) := ∀ j ∉ I, x j = c j

omit [Fintype ι] in
theorem Inside.letter {p : Letter c} (hp : p.1 ∈ I) : Inside c I (atLetter c p) := by
  intro j hj
  exact update_of_ne (show j ≠ p.1 from fun e => hj (e.symm ▸ hp)) _ _

omit [Fintype ι] in
theorem Inside.part_self {x : Word n} (hx : Inside c I x) : part c I x = x := by
  funext i; by_cases hi : i ∈ I <;> first | simp [hi,hx i hi] | simp [hi]

theorem Inside.left {x : Word n} (hx : Inside c Iᶜ x) : splice I c x = x :=
  (part_compl c x I).symm.trans hx.part_self

namespace Frame

theorem lift (h : Frame W c P) (I : Finset ι) :
    ∃ L : (↥(onSide P I) → K) →ₗ[K] Arr n K,
      ∀ f, L f ∈ W ∧ L f c = 0 ∧ ∀ p : ↥(onSide P I), L f (atLetter c p.val) = f p := by
  classical
  choose w hw h0 hd ho using fun p : ↥(onSide P I) => h.pick p.val (mem_side.mp p.property).1
  let L : (↥(onSide P I) → K) →ₗ[K] Arr n K :=
    { toFun := fun f => ∑ p, f p • w p
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  refine ⟨L, fun f => ⟨Submodule.sum_mem _ (fun p _ => smul_mem _ _ (hw p)),?_,?_⟩⟩
  · simp [L,Finset.sum_apply,h0]
  · intro p
    change (∑ q, f q • w q) _ = _
    rw [Finset.sum_apply, sum_eq_single p]
    · simp [hd]
    · intro q _ hq
      have : p.val ≠ q.val := fun e => hq (Subtype.ext e.symm)
      simp [ho q p.val (mem_side.mp p.property).1 this]
    · simp

theorem avoid_two (h : Frame W c P) (hi : 3 ≤ (onSide P I).card) (x y : Word n) :
    ∃ p ∈ onSide P I, ∃ w ∈ W, w c = 0 ∧ w x = 0 ∧ w y = 0 ∧ w (atLetter c p) ≠ 0 := by
  obtain ⟨L,hL⟩ := h.lift I
  let f : (↥(onSide P I) → K) →ₗ[K] K × K :=
    ((LinearMap.proj x).prod (LinearMap.proj y)).comp L
  have ne : ¬Injective f := by
    intro inj
    have := LinearMap.finrank_le_finrank_of_injective inj
    simp only [finrank_pi,Fintype.card_coe,finrank_prod,finrank_self] at this
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at ne
  push Not at ne
  obtain ⟨z,hz,hz'⟩ := ne
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hz'
  exact ⟨p.val,p.property,L z,(hL z).1,(hL z).2.1,congrArg Prod.fst hz,congrArg Prod.snd hz,
    by rwa [(hL z).2.2 p]⟩

theorem slice_dim (h : Frame W c P) (I : Finset ι) (T : Submodule K (Arr n K))
    (ht : ∀ w ∈ W, (flat I w).col c ∈ T) :
    (onSide P I).card + central W c ≤ finrank K T := by
  obtain ⟨L,hL⟩ := h.lift I
  let U := T ⊓ LinearMap.ker (LinearMap.proj c)
  let g : U →ₗ[K] (↥(onSide P I) → K) :=
    { toFun := fun w p => w.val (atLetter c p.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have surj : Surjective g := by
    intro f
    obtain ⟨a,b,d⟩ := hL f
    refine ⟨⟨(flat I (L f)).col c, ht _ a,?_⟩,?_⟩
    · change L f (splice I c c) = 0
      rwa [splice_self]
    · funext p
      change L f (part c I (atLetter c p.val)) = _
      rw [(Inside.letter (mem_side.mp p.property).2).part_self,d]
  have hi : (onSide P I).card ≤ finrank K U := by
    simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_surjective surj
  unfold central
  split <;> rename_i z
  · obtain ⟨w,hw,ne⟩ := z
    have lt : U < T := by
      refine lt_of_le_not_ge inf_le_left fun e => ne ?_
      have hz : w (splice I c c) = 0 := (e (ht _ hw)).2
      rwa [splice_self] at hz
    exact hi.trans_lt (finrank_lt_finrank_of_lt lt)
  · exact hi.trans (finrank_mono inf_le_left)

private theorem matrix_no_center [Infinite K] (h : Frame W c P) (hg : Good W P I)
    (D : Matrix (Word n) (Word n) K) (hd : ∀ w ∈ W, (flat I w - D).rank ≤ 1) : False := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (onSide P I).card from by have := hg.two; omega)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (onSide P Iᶜ).card from by have := hg.compl.two; omega)
  obtain ⟨a,b⟩ := mem_side.mp hp
  obtain ⟨e,d⟩ := mem_side.mp hq
  have pq : p ≠ q := by rintro rfl; exact (mem_compl.mp d) b
  obtain ⟨w,hw,h0,hw1,hw2⟩ := h.pick p a
  obtain ⟨z,hz,z0,hz1,hz2⟩ := h.pick q e
  let x := atLetter c p
  let y := atLetter c q
  have eq (t : K) :
      (0 - D c c) * (t * (w + z) (splice I x y) - D x y) -
      (t - D c y) * (t - D x c) = 0 := by
    have ht := (rank_le_iff_minors _ 1).mp (hd _ (W.smul_mem t (W.add_mem hw hz))) ![c,x] ![c,y]
    rw [det_fin_two] at ht
    change (t * (w + z) (splice I c c) - D c c) * (t * (w + z) (splice I x y) - D x y) -
      (t * (w + z) (splice I c y) - D c y) * (t * (w + z) (splice I x c) - D x c) = 0 at ht
    have ex : splice I x c = x := (Inside.letter b).part_self
    have ey : splice I c y = y := (Inside.letter d).left
    rw [splice_self,ex,ey] at ht
    simpa [x,y,h0,z0,hw1,hz1,hw2 _ e pq.symm,hz2 _ a pq] using ht
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [mem_insert,mem_singleton,not_or] at ht
  apply mul_ne_zero ht.1 (sub_ne_zero.mpr ht.2)
  linear_combination t * eq 1 - eq t + (1-t) * eq 0


end Frame

/-- A normalized copy of the compression identity. -/
structure Pair (W : Submodule K (Arr n K)) (c : Word n) (I : Finset ι) where
  a : Arr n K
  b : Arr n K
  first : a c = 1
  second : b c = 1
  rule : ∀ w ∈ W, ∀ x y, Inside c I x → Inside c Iᶜ y →
    w (splice I x y) = a x * w y + b y * w x - a x * b y * w c

theorem swap_splice (I : Finset ι) (x y : Word n) :
    splice Iᶜ x y = splice I y x := by
  funext i; simp [splice,ite_not]

def Pair.rev (d : Pair W c I) : Pair W c Iᶜ where
  a := d.b
  b := d.a
  first := d.second
  second := d.first
  rule := by
    intro w hw x y hx hy
    rw [compl_compl] at hy
    rw [swap_splice,d.rule w hw y x hy hx]
    ring

theorem Pair.parts (d : Pair W c I) {w} (hw : w ∈ W) (x : Word n) :
    w x = d.a (part c I x) * w (part c Iᶜ x) + d.b (part c Iᶜ x) * w (part c I x)
      - d.a (part c I x) * d.b (part c Iᶜ x) * w c := by
  have e : splice I (part c I x) (part c Iᶜ x) = x := by
    funext i; by_cases hi : i ∈ I <;> simp [splice,hi]
  exact Eq.trans (congrArg w e.symm) <| d.rule _ hw _ _ (show Inside c I (part c I x) from fun j hj => by simp [hj])
    (show Inside c Iᶜ (part c Iᶜ x) from fun j hj => by simp [hj])

namespace Frame

theorem pair [Infinite K] (h : Frame W c P) (low : LowRank W) (hg : Good W P I) :
    Nonempty (Pair W c I) := by
  have bound (J : Finset ι) {r : ℕ} (hr : r ≤ (onSide P J).card + central W c) :
      ColDimGe (flat J) (↑W : Set (Arr n K)) r :=
    fun T ht => hr.trans (h.slice_dim J T (fun w hw => ht w hw (col_mem_mCols _ c)))
  have hb {r : ℕ} (hr : r ≤ (onSide P Iᶜ).card + central W c) :
      ColDimGe (fun w => (flat I w).transpose) (↑W : Set (Arr n K)) r := by
    simpa only [ColDimGe,flat_compl] using bound Iᶜ hr
  have big : 4 ≤ (onSide P I).card + central W c ∨ 4 ≤ (onSide P Iᶜ).card + central W c := by
    have := mass (P := P) I
    have := h.size.1
    omega
  have hp : PolyMat id (flat I : Arr n K → _) := fun x y => .var (splice I x y)
  obtain cen|⟨a,b,ha,hb',H⟩ := center_or_compression (irred_submodule W) hp
    ⟨0,W.zero_mem,rfl⟩ (fun x hx y hy => by rw [← flat_sub]; exact low _ (W.sub_mem hx hy) _)
    (bound I hg.1) (hb hg.2) (big.imp (bound I) hb)
  · exact (h.matrix_no_center hg cen.choose cen.choose_spec).elim
  have rep (w) (hw : w ∈ W) : ∃ f g : Arr n K, ∀ x y,
      w (splice I x y) = a x * g y + b y * f x := by
    obtain ⟨X,hX,Y,hY,e⟩ := mem_sup.mp (H w hw)
    choose f hf using fun x => mem_span_singleton.mp (hY x)
    choose g hg using fun y => mem_span_singleton.mp (hX y)
    refine ⟨f,g,fun x y => ?_⟩
    change flat I w x y = _
    rw [← e, Matrix.add_apply,mul_comm (a x),mul_comm (b y)]
    exact congrArg₂ (· + ·) (congrFun (hg y).symm x) (congrFun (hf x).symm y)
  have ac : a c ≠ 0 := by
    intro z
    have le := h.slice_dim Iᶜ (K ∙ b) (by
      intro w hw
      obtain ⟨f,g,e⟩ := rep w hw
      apply mem_span_singleton.mpr
      refine ⟨f c,?_⟩
      funext y
      change f c * b y = w (splice Iᶜ y c)
      rw [swap_splice,e,z,zero_mul,zero_add,mul_comm])
    rw [finrank_span_singleton hb'] at le
    have := hg.2
    omega
  have bc : b c ≠ 0 := by
    intro z
    have le := h.slice_dim I (K ∙ a) (by
      intro w hw
      obtain ⟨f,g,e⟩ := rep w hw
      apply mem_span_singleton.mpr
      refine ⟨g c,?_⟩
      funext x
      change g c * a x = w (splice I x c)
      rw [e,z,zero_mul,add_zero,mul_comm])
    rw [finrank_span_singleton ha] at le
    have := hg.1
    omega
  refine ⟨⟨fun x => a x / a c,fun y => b y / b c,div_self ac,div_self bc,?_⟩⟩
  intro w hw x y hx hy
  obtain ⟨f,g,e⟩ := rep w hw
  have u : w x = a x * g c + b c * f x := by simpa only [show splice I x c = x from hx.part_self] using e x c
  have t : w y = a c * g y + b y * f c := by simpa only [hy.left] using e c y
  have r : w c = a c * g c + b c * f c := by simpa only [splice_self] using e c c
  rw [e,u,t,r]
  field_simp
  ring

end Frame
end IrreducibleTensorCenters.Tangent
