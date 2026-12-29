module
public import IrreducibleTensorCenters.SevenSetup

/-! # The affine dimension 8 example in four binary factors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FourChart.Eight

open Matrix Module Submodule Two Chart
variable {K : Type} [Field K]

def expo : Fin 9 → Fin 2 → ℕ :=
  ![ ![ 2, 0], ![ 0, 0], ![ 1, 0], ![ 0, 1], ![ 1, 1], ![ 3, 0], ![ 0, 2], ![ 2, 1], ![ 4, 0]]

def coef (K : Type) [Field K] : Fin 9 → K := ![ 1, 0, 0, 0, -1, 0, 0, 0, 0]
def base (K : Type) [Field K] : A K := spike 0 0 1 1 + spike 1 1 0 0 + spike 0 1 0 1
def vectors (K : Type) [Field K] : Fin 9 → A K :=
  ![0, spike 0 0 0 0,
    spike 0 0 0 1 + spike 0 1 0 0,
    spike 0 0 1 0 + spike 1 0 0 0,
    spike 0 1 1 0 + spike 1 0 0 1 + spike 0 0 1 1 + spike 1 1 0 0 + spike 0 1 0 1,
    spike 0 1 1 1 + spike 1 1 0 1,
    spike 1 0 1 0,
    spike 1 0 1 1 + spike 1 1 1 0,
    spike 1 1 1 1]

def coord : Fin 8 → Word shape :=
  ![ cell 0 0 0 0, cell 0 0 0 1, cell 0 0 1 0, cell 0 1 1 0, cell 0 1 1 1, cell 1 0 1 0, cell 1 0 1 1, cell 1 1 1 1]

def f (v : Fin 2 → K) := v 0 ^ 2 - v 0 * v 1
def P (v : Fin 2 → K) : M K := !![1,v 0;v 1,v 0 ^ 2]
def Q (v : Fin 2 → K) : M K := (f v)⁻¹ • P v
def point (v : Fin 2 → K) := pair (P v) (Q v)
def family (K : Type) [Field K] : Set (A K) :=
  point '' {v : Fin 2 → K | f v ≠ 0}

theorem den (x : Fin 2 → K) : f x = ∑ i, power (expo i) x * coef K i := by
  simp [Fin.sum_univ_succ,power,expo,Fin.prod_univ_succ,coef,f,sub_eq_add_neg]

theorem witness : ∃ x : Fin 2 → K, f x ≠ 0 :=
  ⟨![1,0],by simp [f]⟩

set_option maxHeartbeats 2000000 in
theorem rep (x : Fin 2 → K) (hx : f x ≠ 0) :
    f x • (point x - base K) = ∑ i, power (expo i) x • vectors K i := by
  funext w
  rw [cell_eq w]
  generalize w 0 = a
  generalize w 1 = b
  generalize w 2 = c
  generalize w 3 = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_succ,power,expo,Fin.prod_univ_succ,vectors,base,spike,cell,
      point,pair,P,Q] <;> field_simp <;> unfold f <;> ring

variable [Infinite K]

theorem irred : Irred id (family K) :=
  irred_chart expo (coef K) (vectors K) (base K) f den witness point rep

theorem directions : diffSpan K (family K) = span K (Set.range (vectors K)) :=
  span_chart expo (by
    intro i j
    exact (by decide : ∀ i j, expo i = expo j → i = j) i j)
    (coef K) (vectors K) (base K) 0 rfl one_ne_zero f den witness point rep

set_option maxHeartbeats 1200000 in
theorem dim : finrank K (diffSpan K (family K)) = 8 := by
  rw [directions]
  apply chart_dimension (vectors K) rfl coord
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coord,vectors,cell,spike]

theorem detect : Detects (family K) cut := by
  have m (i) : vectors K i ∈ diffSpan K (family K) := by rw [directions];exact subset_span ⟨i,rfl⟩
  apply detect_minor (add_mem (add_mem (m 1) (m 6)) (m 8))
    ![cell 0 0 0 0,cell 1 0 0 0,cell 1 1 0 0]
    ![cell 0 0 0 0,cell 0 0 1 0,cell 0 0 1 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vectors,cut,spike,splice,cell]

omit [Infinite K] in
theorem scale (x : Fin 2 → K) (hx : f x ≠ 0) :
    (P x).det * (Q x).det = 1 := by
  have h : (P x).det = f x := by simp [P,f,det_fin_two]
  rw [Q,← h];exact det_scale_inv (h.trans_ne hx)

theorem cand : Candidate (family K) := by
  apply paired_candidate P Q scale _ irred detect
  intro x hx y hy
  have e (v : Fin 2 → K) (hv : f v ≠ 0) : (P v).det • Q v = P v := by
    have h : (P v).det = f v := by simp [P,f,det_fin_two]
    rw [h,Q,smul_inv_smul₀ hv]
  rw [e x hx,e y hy]

theorem active_four : (active (family K)).card = 4 := four_active _ cand detect

theorem eight_boundary :
    Candidate (family K) ∧ Detects (family K) cut ∧ (active (family K)).card = 4 ∧
      finrank K (diffSpan K (family K)) = 8 ∧ IsFour (family K) :=
  ⟨cand,detect,active_four,dim,four_rigid cand ⟨cut,detect⟩ active_four dim.ge⟩

end IrreducibleTensorCenters.FourChart.Eight
