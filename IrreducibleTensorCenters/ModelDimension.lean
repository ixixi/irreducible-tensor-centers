module

public import IrreducibleTensorCenters.DimensionBasic
public import IrreducibleTensorCenters.ModelCharts
public import IrreducibleTensorCenters.ModelProduct

/-! # Krull dimensions from dominant maps in both directions -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open scoped ENat
open Finset

variable {A σ τ K : Type} [Field K] [Infinite K]

theorem DimChart.dimension [Finite σ] [Fintype τ]
    {coord : A → σ → K} {S : Set A} (d : DimChart coord S τ) (hi : Irred coord S) :
    familyDim coord S = (Fintype.card τ : ℕ) := by
  let U := {t ∈ (Set.univ : Set (τ → K)) | d.source t ≠ 0}
  let T := {x ∈ S | d.target x ≠ 0}
  have eu : ∃ t ∈ (Set.univ : Set (τ → K)), d.source t ≠ 0 := by
    obtain ⟨t,ht⟩ := d.exists_source
    exact ⟨t,Set.mem_univ _,ht⟩
  have et : ∃ x ∈ S, d.target x ≠ 0 := by
    obtain ⟨t,ht⟩ := d.exists_source
    obtain ⟨x,hx,hx',_⟩ := d.onto _ ht
    exact ⟨x,hx,hx'⟩
  have iu : Irred id U := (Irred.univ K τ).open_ne d.source_poly eu
  have it : Irred coord T := hi.open_ne d.target_poly et
  have hu : familyDim id U = (Fintype.card τ : ℕ) :=
    ((Irred.univ K τ).dim_open d.source_poly eu).trans (familyDim_univ K τ)
  have ht : familyDim coord T = familyDim coord S := hi.dim_open d.target_poly et
  have f : T ⊆ d.forward '' U := by
    intro x hx
    obtain ⟨t,ht,e⟩ := d.cover x hx.1 hx.2
    exact ⟨t,⟨Set.mem_univ _,ht⟩,e⟩
  have g : U ⊆ d.back '' T := by
    intro t ht
    obtain ⟨x,hx,hx',e⟩ := d.onto _ ht.2
    exact ⟨x,⟨hx,hx'⟩,e⟩
  rw [← ht,← hu]
  apply le_antisymm
  · apply (familyDim_mono coord f).trans
    apply iu.dim_image_le d.forward
    intro i
    obtain ⟨p,q,hp,hq,h⟩ := d.forward_rat i
    exact ⟨p,q,hp,hq,fun t ht => h t ht.2⟩
  · apply (familyDim_mono id g).trans
    apply it.dim_image_le d.back
    intro i
    obtain ⟨p,q,hp,hq,h⟩ := d.back_rat i
    exact ⟨p,q,hp,hq,fun x hx => h x hx.1 hx.2⟩

theorem Cone.familyDim_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] [Infinite K] (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i) :
    familyDim id (Cone n K) = ((1 + ∑ i, (n i - 1) : ℕ) : WithBot ℕ∞) := by
  let c : Word n := fun i => ⟨0,by have := hn i; omega⟩
  rw [← Cone.card c]
  exact (Cone.dimChart c).dimension (Cone.irred K n)

theorem rankCone_one_dim (K : Type) [Field K] [Infinite K] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    familyDim matrixCoords (rankCone K m n 1) = ((m+n-1 : ℕ) : WithBot ℕ∞) := by
  let r : Fin m := ⟨0,hm⟩
  let s : Fin n := ⟨0,hn⟩
  rw [show m+n-1 = (m-1)+(n-1)+1 by omega,← RankOne.card r s]
  exact (RankOne.dimChart r s).dimension (rankCone_irred K m n 1)

namespace ProductCone

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)]
variable (i j k : ι) (v : Fin (n j)) (w : Fin (n k))

theorem familyDim_eq (K : Type) [Field K] [Infinite K] (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (hv : v ≠ 0) (hw : w ≠ 0) :
    familyDim id (family i j k v w K) = ((n i + 3 : ℕ) : WithBot ℕ∞) := by
  rw [show n i + 3 = n i + 4 - 1 by omega,
    ← rankCone_one_dim K (NeZero.pos (n i)) (show 0 < 4 from by decide)]
  apply le_antisymm
  · rw [family_as_image]
    exact (rankCone_irred K (n i) 4 1).dim_poly_le (putMatrix i j k v w) (put_poly i j k v w)
  · have sub : rankCone K (n i) 4 1 ⊆ readMatrix i j k v w '' family i j k v w K := by
      intro X hx
      rw [family_as_image]
      exact ⟨_,⟨X,hx,rfl⟩,read_put i j k v w ij ik jk hv hw X⟩
    exact (familyDim_mono matrixCoords sub).trans
      ((irred i j k v w).dim_poly_le (readMatrix i j k v w) (read_poly i j k v w))

end ProductCone
end IrreducibleTensorCenters
