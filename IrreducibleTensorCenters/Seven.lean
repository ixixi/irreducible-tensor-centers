module
public import IrreducibleTensorCenters.SevenChart
public import IrreducibleTensorCenters.SevenEight

/-! # Sharpness: a pair of independent directions with a common column line -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Two Finset

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}
variable {D : Arr n K} {φ : M K ≃ₗ[K] M K}
variable {g : Grid S I} {h : Grid S Iᶜ}

theorem Grid.direction_symm (hs : ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K)
    {z} (hz : z ∈ diffSpan K S) (a b : Ix) :
    g.normalized h φ z a b = g.normalized h φ z b a := by
  have he : g.normalized h φ z ∈ diffSpan K (squares K) := by
    induction hz using span_induction with
    | mem z hz =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hz
      rw [← sub_sub_sub_cancel_right x y D,map_sub]
      exact sub_mem_diffSpan K (hs _ hx) (hs _ hy)
    | zero => rw [map_zero];exact zero_mem _
    | add x y _ _ h₁ h₂ => rw [map_add];exact add_mem h₁ h₂
    | smul c x _ hx => rw [map_smul];exact smul_mem _ c hx
  obtain ⟨X,hX⟩ := squares_direction_le K he
  rw [← hX]
  exact symPull_symm _ _ _

theorem Grid.direction_exchange (hs : ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K)
    {z w : Arr n K} (hz : z ∈ diffSpan K S) (hw : w ∈ diffSpan K S)
    (hu : ∃ u p q : Word n → K, flat I z = vecMulVec u p ∧ flat I w = vecMulVec u q)
    {b : Word n} (hb : w b ≠ 0) (h0 : z b = 0) : z = 0 := by
  obtain ⟨u,p,q,hp,hq⟩ := hu
  let L := g.normalized h φ
  have factor (v r : Arr n K) (hv : flat I v = vecMulVec u r) (i j : Ix) :
      L v i j = u (g.pick i) * φ (asMat (r ∘ h.pick)) j.1 j.2 := by
    change φ (asMat (g.sample h v i)) j.1 j.2 = _
    have eq : asMat (g.sample h v i) = u (g.pick i) • asMat (r ∘ h.pick) := by
      ext a c
      exact congrArg (fun M : Matrix (Word n) (Word n) K => M (g.pick i) (h.pick (a,c))) hv
    rw [eq,map_smul];rfl
  have swap (a b c d : Ix) : L z a b * L w c d = L z c b * L w a d := by
    rw [factor z p hp,factor z p hp,factor w q hq,factor w q hq]
    ring
  have symz (a b) : L z a b = L z b a := Grid.direction_symm hs hz a b
  have symw (a b) : L w a b = L w b a := Grid.direction_symm hs hw a b
  apply g.normalized_inj h φ hz
  ext a c
  have eq : L z a c • w - L w a c • z = 0 := by
    apply g.normalized_inj h φ (sub_mem (smul_mem _ _ hw) (smul_mem _ _ hz))
    rw [map_sub,map_smul,map_smul,sub_eq_zero]
    ext i j
    change L z a c * L w i j = L w a c * L z i j
    rw [symz a c,swap,symz i a,symw c j,swap,symz j i,mul_comm]
  have t := congrFun eq b
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h0,mul_zero,sub_zero,Pi.zero_apply] at t
  exact (mul_eq_zero.mp t).resolve_right hb

namespace FourChart.Seven

def unit (i : Fin 4) : Word shape := fun j => if j = i then 1 else 0

theorem spikes [Infinite K] (i : Fin 4) :
    (Pi.single (0 : Word shape) (1 : K) : A K) ∈ diffSpan K (family K) ∧
    (Pi.single (unit i) (1 : K) : A K) ∈ diffSpan K (family K) := by
  have m (j) : vectors K j ∈ diffSpan K (family K) := by
    rw [directions];exact subset_span ⟨j,rfl⟩
  have eq (v : Word shape) : Pi.single v (1 : K) = spike (v 0) (v 1) (v 2) (v 3) := by
    funext w
    have e : w = v ↔ w 0 = v 0 ∧ w 1 = v 1 ∧ w 2 = v 2 ∧ w 3 = v 3 := by
      refine ⟨by rintro rfl; simp,fun t => ?_⟩
      rw [cell_eq w,cell_eq v,t.1,t.2.1,t.2.2.1,t.2.2.2]
    simp only [Pi.single_apply,e,spike]
  rw [eq,eq]
  exact ⟨m 1,by fin_cases i; exact m 6;exact m 4;exact m 3;exact m 2⟩

theorem split_single (I : Finset (Fin 4)) (v : Word shape) :
    flat I (Pi.single v (1 : K) : A K) = vecMulVec
      (fun a => if ∀ i ∈ I, a i = v i then 1 else 0)
      (fun a => if ∀ i ∈ Iᶜ, a i = v i then 1 else 0) := by
  ext a b
  have e : splice I a b = v ↔ (∀ i ∈ I, a i = v i) ∧ (∀ i ∈ Iᶜ, b i = v i) := by
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [splice,hi] using congrFun h i,
        fun i hi => by simpa [splice,mem_compl.mp hi] using congrFun h i⟩
    · rintro ⟨h,t⟩
      funext j
      by_cases hj : j ∈ I
      · simp [splice,hj,h j hj]
      · simp [splice,hj,t j (mem_compl.mpr hj)]
  simp only [flat_apply,Pi.single_apply,e,vecMulVec_apply]
  split_ifs <;> simp_all

theorem not_four [Infinite K] : ¬ IsFour (family K) := by
  rintro ⟨I,_,_,g,h,D,φ,-,-,hs⟩
  obtain ⟨hz,hw⟩ := spikes (K := K) h.i
  have he : unit h.i ≠ 0 := fun ht => by simpa [unit] using congrFun ht h.i
  have hni := mem_compl.mp (mem_inter.mp h.hi).1
  have t := Grid.direction_exchange hs hz hw (b := unit h.i) (by
    rw [split_single,split_single]
    have e (a : Word shape) : (∀ i ∈ I, a i = unit h.i i) ↔ ∀ i ∈ I, a i = (0 : Word shape) i := by
      have hx (i) (hi : i ∈ I) : unit h.i i = 0 := by simp [unit,show i ≠ h.i from fun e => hni (e ▸ hi)]
      exact ⟨fun h i hi => (h i hi).trans (hx i hi),
        fun h i hi => (h i hi).trans (hx i hi).symm⟩
    simp only [e]
    exact ⟨_,_,_,rfl,rfl⟩) (by simp) (by simp [he])
  simpa using congrFun t 0

theorem seven_counterexample [Infinite K] :
    Candidate (family K) ∧ Detects (family K) cut ∧ (active (family K)).card = 4 ∧
      finrank K (diffSpan K (family K)) = 7 ∧ ¬ IsFour (family K) :=
  ⟨cand,detect,active_four,dim,not_four⟩

end FourChart.Seven
end IrreducibleTensorCenters
