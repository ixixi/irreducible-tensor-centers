module

public import IrreducibleTensorCenters.Geometry
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Direction spaces and irreducibility of linear subspaces. -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Finset
variable {K : Type} [Field K]

theorem diffSpan_submodule {M : Type} [AddCommGroup M] [Module K M] (W : Submodule K M) :
    diffSpan K (↑W : Set M) = W := by
  rw [diffSpan_eq_span_sub K W.zero_mem]
  simp

theorem irred_submodule {σ : Type} [Fintype σ] [Infinite K] (W : Submodule K (σ → K)) :
    Irred id (↑W : Set (σ → K)) := by
  classical
  let b := Module.finBasis K W
  let f := fun z : Fin (finrank K W) → K => ∑ j, z j • (b j).val
  have e : (↑W : Set (σ → K)) = f '' Set.univ := by
    ext w
    constructor
    · intro h
      refine ⟨b.repr ⟨w,h⟩,Set.mem_univ _,?_⟩
      have H := congrArg W.subtype (b.sum_repr ⟨w,h⟩)
      rw [map_sum] at H
      simpa only [f,map_smul,Submodule.subtype_apply] using H
    · rintro ⟨z,_,rfl⟩
      exact Submodule.sum_mem W fun j _ => smul_mem W _ (b j).property
  rw [e]
  apply (Irred.univ K _).image (F := f)
  intro i
  simp only [id_eq,f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact PolyFn.sum _ (fun j _ => (PolyFn.var j).mul (.const _))

end IrreducibleTensorCenters
