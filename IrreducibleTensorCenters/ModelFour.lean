module

public import IrreducibleTensorCenters.ModelCharts
public import IrreducibleTensorCenters.RealizeFourChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The open chart of the normalized-square model -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FourChart
open Matrix Two

variable {K : Type} [Field K]

def param (t : Fin 3 → K) : M K := !![1,t 0;t 1,t 2]

def recover (x : A K) : Fin 3 → K :=
  ![x (cell 0 0 0 1), x (cell 0 0 1 0), x (cell 0 0 1 1)]

theorem param_poly (i j : Fin 2) : PolyFn id (fun z : Fin 3 → K => param z i j) := by
  fin_cases i <;> fin_cases j
  · exact .const 1
  · exact .var 0
  · exact .var 1
  · exact .var 2

theorem param_det_poly : PolyFn id (fun z : Fin 3 → K => (param z).det) := by
  simp only [Matrix.det_fin_two]
  exact ((param_poly _ _).mul (param_poly _ _)).sub ((param_poly _ _).mul (param_poly _ _))

theorem scaled_square (a : K) (ha : a ≠ 0) (P : M K) (hp : P.det ≠ 0) :
    (a • P).det ≠ 0 ∧ square (a • P) = square P := by
  have hs : (a • P).det = a^2 * P.det := by rw [Matrix.det_smul,Fintype.card_fin]
  refine ⟨by rw [hs]; exact mul_ne_zero (pow_ne_zero _ ha) hp,?_⟩
  ext i j
  simp only [square,Matrix.of_apply,hs,Matrix.smul_apply,smul_eq_mul]
  field_simp

theorem cover (x : A K) (hx : x ∈ model K) (h : x (cell 0 0 0 0) ≠ 0) :
    ∃ t : Fin 3 → K, (param t).det ≠ 0 ∧ pack (square (param t)) = x := by
  obtain ⟨_,⟨P,hp,rfl⟩,rfl⟩ := hx
  change P.det⁻¹ * (P 0 0 * P 0 0) ≠ 0 at h
  have ha := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  let a := (P 0 0)⁻¹
  let t : Fin 3 → K := ![a * P 0 1,a * P 1 0,a * P 1 1]
  have e : param t = a • P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [param,t,a,ha]
  obtain ⟨h₀,h₁⟩ := scaled_square a (inv_ne_zero ha) P hp
  exact ⟨t,by rwa [e],by rw [e,h₁]⟩

theorem recover_param (t : Fin 3 → K) (h : (param t).det ≠ 0) :
    let x := pack (square (param t))
    x (cell 0 0 0 0) ≠ 0 ∧ (fun i => recover x i / x (cell 0 0 0 0)) = t := by
  let x := pack (square (param t))
  have base : x (cell 0 0 0 0) = (param t).det⁻¹ := by
    change (param t).det⁻¹ * (1 * 1) = _
    simp
  change x _ ≠ 0 ∧ (fun i => recover x i / x (cell 0 0 0 0)) = t
  refine ⟨by rw [base]; exact inv_ne_zero h,funext fun i => ?_⟩
  have he : recover x i = (param t).det⁻¹ * (1 * t i) := by fin_cases i <;> rfl
  rw [he,base,one_mul]
  field_simp

def dimChart (K : Type) [Field K] : DimChart id (model K) (Fin 3) where
  source := fun t => (param t).det
  target := fun x => x (cell 0 0 0 0)
  forward := fun t => pack (square (param t))
  back := fun x i => recover x i / x (cell 0 0 0 0)
  source_poly := param_det_poly
  target_poly := .var _
  exists_source := ⟨![0,0,1],by simp [param,Matrix.det_fin_two]⟩
  forward_rat := by
    intro w
    refine ⟨_,_,(param_poly (w 0) (w 1)).mul (param_poly (w 2) (w 3)),
      param_det_poly,fun z hz => ⟨hz,?_⟩⟩
    change (param z).det⁻¹ * (param z (w 0) (w 1) * param z (w 2) (w 3)) * (param z).det = _
    field_simp
  back_rat := by
    intro i
    have p : PolyFn id (fun x : A K => recover x i) := by
      fin_cases i
      · exact .var (cell 0 0 0 1)
      · exact .var (cell 0 0 1 0)
      · exact .var (cell 0 0 1 1)
    exact ⟨_,_,p,.var _,fun _ _ h => ⟨h,div_mul_cancel₀ _ h⟩⟩
  cover := cover
  onto := fun t ht => ⟨_,⟨_,⟨param t,ht,rfl⟩,rfl⟩,recover_param t ht⟩

end IrreducibleTensorCenters.FourChart
