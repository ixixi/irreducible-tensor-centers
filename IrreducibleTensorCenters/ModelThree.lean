module

public import IrreducibleTensorCenters.ModelCharts
public import IrreducibleTensorCenters.RealizeThreeChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Recovering three parameters from the exceptional matrix family -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.ThreeChart

variable {K : Type} [Field K]

theorem dim_denominator_poly : PolyFn id (g (K := K)) :=
  ((PolyFn.const 1).add (.var 2)).sub ((PolyFn.var 0).mul (.var 1))

theorem dim_numerator_poly (i j : Fin 3) :
    PolyFn id (fun z : Fin 3 → K => num z i j) := by
  have p (i : Fin 3) : PolyFn id (fun z : Fin 3 → K => z i) := .var i
  have m (i : Fin 3) : PolyFn id (fun z : Fin 3 → K => -z i) := by
    simpa only [zero_sub,id_eq] using (PolyFn.const 0).sub (p i)
  fin_cases i <;> fin_cases j <;> simp [num,sq,-neg_mul] <;>
    repeat' first | exact p _ | exact m _ | apply PolyFn.add | apply PolyFn.sub | apply PolyFn.mul

def recoverDen (x : A K) : K := 1 - x (cell 1 0)

def recoverNum (x : A K) : Fin 3 → K :=
  ![-x (cell 1 2),-x (cell 2 0),x (cell 1 0) - x (cell 2 2)]

theorem recover_den (z : Fin 3 → K) (hz : g z ≠ 0) : recoverDen (point z) = (g z)⁻¹ := by
  change 1 - (g z)⁻¹ * (z 2 - z 0 * z 1) = _
  field_simp
  unfold g; ring

theorem recover_three (z : Fin 3 → K) (hz : g z ≠ 0) :
    (fun i => recoverNum (point z) i / recoverDen (point z)) = z := by
  funext i
  rw [recover_den z hz]
  fin_cases i <;> simp [recoverNum,point,cell,num] <;> field_simp; ring

def dimChart (K : Type) [Field K] : DimChart id (family K) (Fin 3) where
  source := g
  target := recoverDen
  forward := point
  back := fun x i => recoverNum x i / recoverDen x
  source_poly := dim_denominator_poly
  target_poly := (PolyFn.const 1).sub (.var (cell 1 0))
  exists_source := ⟨0,by simp [g]⟩
  forward_rat := by
    intro w
    refine ⟨_,_,dim_numerator_poly (w false) (w true),dim_denominator_poly,fun z hz => ⟨hz,?_⟩⟩
    simp only [id_eq,point]
    field_simp
  back_rat := by
    intro i
    have p : PolyFn id (fun x : A K => recoverNum x i) := by
      have hn (w) : PolyFn id (fun x : A K => -x w) := by
        simpa only [zero_sub,id_eq] using (PolyFn.const 0).sub
          (PolyFn.var (coord := (id : A K → A K)) w)
      fin_cases i
      · exact hn (cell 1 2)
      · exact hn (cell 2 0)
      · exact (PolyFn.var (cell 1 0)).sub (.var (cell 2 2))
    exact ⟨_,_,p,(PolyFn.const 1).sub (.var (cell 1 0)),fun _ _ h => ⟨h,div_mul_cancel₀ _ h⟩⟩
  cover := fun _ hx _ => hx
  onto := fun t ht => ⟨point t,⟨t,ht,rfl⟩,by rw [recover_den t ht];exact inv_ne_zero ht,
    recover_three t ht⟩

end IrreducibleTensorCenters.ThreeChart
