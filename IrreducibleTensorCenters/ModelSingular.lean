module

public import IrreducibleTensorCenters.ModelDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Eight free coordinates on the singular three-by-three cone -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix

theorem complete_singular {K : Type} [Field K] {a b c d e f g h : K}
    (hu : a * e - b * d ≠ 0) :
    ∃ t : K, !![a,b,c; d,e,f; g,h,t].rank ≤ 2 := by
  let t := (a*f*h + c*e*g - b*f*g - c*d*h) / (a*e - b*d)
  let X := !![a,b,c; d,e,f; g,h,t]
  have hz : X.det = 0 := by
    simp [X,det_fin_three,t]
    field_simp
    ring
  refine ⟨t,?_⟩
  change X.rank ≤ 2
  by_contra! hr
  have he := le_antisymm X.rank_le_card_width (by rw [Fintype.card_fin]; exact hr)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr he))).ne_zero hz

theorem singular_dim_lower (K : Type) [Field K] [Infinite K] :
    8 ≤ familyDim matrixCoords (rankCone K 3 3 2) := by
  let p := fun z : Fin 8 → K => z 0 * z 4 - z 1 * z 3
  have hp : PolyFn id p :=
    ((PolyFn.var 0).mul (.var 4)).sub ((PolyFn.var 1).mul (.var 3))
  have hn : ∃ z ∈ (Set.univ : Set (Fin 8 → K)), p z ≠ 0 :=
    ⟨![1,0,0,0,1,0,0,0], Set.mem_univ _, by simp [p]⟩
  let U := {z ∈ (Set.univ : Set (Fin 8 → K)) | p z ≠ 0}
  have hu : familyDim id U = 8 := by
    rw [show familyDim id U = _ from (Irred.univ K (Fin 8)).dim_open hp hn,
      familyDim_univ K (Fin 8),Fintype.card_fin]
    norm_num
  let index : Fin 8 → Fin 3 × Fin 3 :=
    ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)]
  let F := fun X : Matrix (Fin 3) (Fin 3) K => fun i => matrixCoords X (index i)
  have sub : U ⊆ F '' rankCone K 3 3 2 := by
    intro z hz
    obtain ⟨t,ht⟩ := complete_singular (c := z 2) (f := z 5) (g := z 6) (h := z 7)
      (show z 0 * z 4 - z 1 * z 3 ≠ 0 from hz.2)
    refine ⟨!![z 0,z 1,z 2; z 3,z 4,z 5; z 6,z 7,t],ht,?_⟩
    funext i
    fin_cases i <;> rfl
  rw [← hu]
  exact (familyDim_mono id sub).trans
    ((rankCone_irred K 3 3 2).dim_poly_le F (fun i => .var (index i)))

end IrreducibleTensorCenters
