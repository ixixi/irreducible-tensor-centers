module
public import IrreducibleTensorCenters.SevenSetup

/-! # The affine dimension 7 example in four binary factors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FourChart.Seven

open Matrix Module Submodule Two Chart
variable {K : Type} [Field K]

def expo : Fin 8 → Fin 3 → ℕ :=
  ![ ![ 0, 1, 0], ![ 1, 1, 1], ![ 1, 1, 0], ![ 1, 0, 0], ![ 0, 1, 1], ![ 0, 0, 0], ![ 0, 2, 1], ![ 0, 2, 0]]

def coef (K : Type) [Field K] : Fin 8 → K := ![ 1, 0, 0, 0, 0, 0, 0, 0]
def base (K : Type) [Field K] : A K := spike 0 1 0 1 + spike 1 0 1 0
def vectors (K : Type) [Field K] : Fin 8 → A K :=
  ![0, spike 0 0 0 0,
    spike 0 0 0 1,
    spike 0 0 1 0,
    spike 0 1 0 0,
    spike 0 1 1 0,
    spike 1 0 0 0,
    spike 1 0 0 1]

def coord : Fin 7 → Word shape :=
  ![ cell 0 0 0 0, cell 0 0 0 1, cell 0 0 1 0, cell 0 1 0 0, cell 0 1 1 0, cell 1 0 0 0, cell 1 0 0 1]

def f (v : Fin 3 → K) := v 1
def P (v : Fin 3 → K) : M K := !![v 0,1;v 1,0]
def Q (v : Fin 3 → K) : M K := !![v 2,1;(v 1)⁻¹,0]
def point (v : Fin 3 → K) := pair (P v) (Q v)
def family (K : Type) [Field K] : Set (A K) :=
  point '' {v : Fin 3 → K | f v ≠ 0}

theorem point_entry (v : Fin 3 → K) : point v (cell 0 1 0 1) = 1 := by
  change (1 : K) * 1 = 1
  exact one_mul _

theorem point_rank (v : Fin 3 → K) : (flat cut (point v)).rank = 1 := by
  refine le_antisymm (pair_rank (P v) (Q v)) (rank_pos_flat cut ?_)
  intro h
  have e := point_entry v
  rw [h] at e
  exact zero_ne_one e

theorem family_rank {X : A K} (hx : X ∈ family K) : (flat cut X).rank = 1 := by
  obtain ⟨v,_,rfl⟩ := hx
  exact point_rank v

theorem den (x : Fin 3 → K) : f x = ∑ i, power (expo i) x * coef K i := by
  simp [Fin.sum_univ_succ,power,expo,Fin.prod_univ_succ,coef,f]

theorem witness : ∃ x : Fin 3 → K, f x ≠ 0 :=
  ⟨![0,1,0],by simp [f]⟩

set_option maxHeartbeats 2000000 in
theorem rep (x : Fin 3 → K) (hx : f x ≠ 0) :
    f x • (point x - base K) = ∑ i, power (expo i) x • vectors K i := by
  funext w
  rw [cell_eq w]
  generalize w 0 = a
  generalize w 1 = b
  generalize w 2 = c
  generalize w 3 = d
  unfold f at hx
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_succ,power,expo,Fin.prod_univ_succ,vectors,base,spike,cell,
      point,pair,P,Q,f,hx] <;> field_simp

variable [Infinite K]

theorem irred : Irred id (family K) :=
  irred_chart expo (coef K) (vectors K) (base K) f den witness point rep

theorem directions : diffSpan K (family K) = span K (Set.range (vectors K)) :=
  span_chart expo (by
    intro i j
    exact (by decide : ∀ i j, expo i = expo j → i = j) i j)
    (coef K) (vectors K) (base K) 0 rfl one_ne_zero f den witness point rep

set_option maxHeartbeats 1200000 in
theorem dim : finrank K (diffSpan K (family K)) = 7 := by
  rw [directions]
  apply chart_dimension (vectors K) rfl coord
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coord,vectors,cell,spike]

theorem detect : Detects (family K) cut := by
  have m (i) : vectors K i ∈ diffSpan K (family K) := by rw [directions];exact subset_span ⟨i,rfl⟩
  apply detect_minor (add_mem (add_mem (m 1) (m 5)) (m 7))
    ![cell 0 0 0 0,cell 0 1 0 0,cell 1 0 0 0]
    ![cell 0 0 0 0,cell 0 0 1 0,cell 0 0 0 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vectors,cut,spike,splice,cell]

omit [Infinite K] in
theorem scale (x : Fin 3 → K) (hx : f x ≠ 0) :
    (P x).det * (Q x).det = 1 := by
  simpa [P,Q,f,det_fin_two] using mul_inv_cancel₀ hx

theorem cand : Candidate (family K) := by
  apply paired_candidate P Q scale _ irred detect
  intro x hx y hy
  change x 1 ≠ 0 at hx
  change y 1 ≠ 0 at hy
  simp [P,Q,detPolar,det_fin_two,hx,hy]
  ring

theorem active_four : (active (family K)).card = 4 := four_active _ cand detect

end IrreducibleTensorCenters.FourChart.Seven
