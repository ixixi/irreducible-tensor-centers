module

public import IrreducibleTensorCenters.Dimension

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module
open scoped ENat

variable {K σ τ : Type} [Field K] {S T : Set (σ → K)}

theorem Irred.dim_relative (hi : Irred id S) (ho : RelativeOpen S T) (hne : T.Nonempty) :
    familyDim id T = familyDim id S := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hf,hn,ht⟩ := ho.2 _ hx
  apply le_antisymm (familyDim_mono _ ho.1)
  rw [← hi.dim_open hf ⟨x,ho.1 hx,hn⟩]
  exact familyDim_mono id fun y hy => ht y hy.1 hy.2

theorem Irred.dim_iff_dense [Finite σ] (hi : Irred id S) (hs : T ⊆ S) :
    familyDim id T = familyDim id S ↔ S ⊆ zClosure T := by
  constructor
  · have := hi.prime
    obtain ⟨d,hd,_⟩ :=
      normalized_dimension K (MvPolynomial σ K ⧸ pointIdeal id S)
    intro he
    exact hi.dim_dense hs hd (he.trans hd).ge
  intro h
  apply le_antisymm (familyDim_mono _ hs)
  exact (familyDim_mono _ h).trans_eq (familyDim_closure T)

theorem Irred.dim_affine_image [Fintype σ] [Fintype τ] (hi : Irred id S)
    (f : (σ → K) →ₗ[K] (τ → K)) (c : τ → K)
    (h : ∀ x ∈ diffSpan K S, f x = 0 → x = 0) :
    familyDim id ((fun x => f x + c) '' S) = familyDim id S := by
  have hp : ∀ i, PolyFn id (fun x => f x i) := PolyFn.linear_coord f
  have hu := (hi.image (coord' := id) (F := f) hp).dim_sub (-c)
  rw [hi.dim_linear_diff f h,Set.image_image] at hu
  simpa using hu

theorem dim_affine_iff [Infinite K] [Fintype σ] {x : σ → K} (hx : x ∈ S) :
    familyDim id S = finrank K (diffSpan K S) ↔
      zClosure S = {y | y-x ∈ diffSpan K S} := by
  refine ⟨fun h => dim_affine_eq hx h.ge, fun e => ?_⟩
  rw [← familyDim_closure S,e,familyDim_affine]

end IrreducibleTensorCenters
