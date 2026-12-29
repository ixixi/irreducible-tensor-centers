module
public import IrreducibleTensorCenters.RealizeChart

/-! # A rational chart of three-by-three matrices -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.ThreeChart
open Matrix
variable {K : Type} [Field K]

abbrev shape : Bool → ℕ := fun _ => 3
abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K
abbrev A (K : Type) := Arr shape K

def g (v : Fin 3 → K) := 1 + v 2 - v 0 * v 1

def alt (v : Fin 3 → K) : Mat K :=
  !![0,-v 2,v 1;v 2,0,-v 0;-v 1,v 0,0]

def C (K : Type) [Field K] : Mat K := !![0,1,0;0,0,0;0,0,1]

def num (v : Fin 3 → K) : Mat K :=
  let x := v 0
  let y := v 1
  let z := v 2
  !![y^2,-x*y-z-z^2,y+y*z;z-x*y,x^2,-x;-y,x+x*z,-x*y]

def point (v : Fin 3 → K) (w : Word shape) : K := (g v)⁻¹ * num v (w false) (w true)

def family (K : Type) [Field K] : Set (A K) := point '' {v : Fin 3 → K | g v ≠ 0}

def cell (i j : Fin 3) : Word shape := fun b => if b then j else i

def read (t : A K) : Mat K := Matrix.of fun i j => t (cell i j)

theorem chart_eq (v : Fin 3 → K) :
    (1 + alt v * C K) * num v = g v • alt v := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [alt,num,C,g] <;> ring

theorem chart_den (v : Fin 3 → K) : (1 + alt v * C K).det = g v := by
  simp only [Matrix.det_fin_three,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three]
  simp [alt,C,g]

theorem point_eq (v : Fin 3 → K) (h : g v ≠ 0) :
    (1 + alt v * C K) * read (point v) = alt v := by
  have e : read (point v) = (g v)⁻¹ • num v := rfl
  rw [e,Matrix.mul_smul,chart_eq,inv_smul_smul₀ h]

end IrreducibleTensorCenters.ThreeChart
