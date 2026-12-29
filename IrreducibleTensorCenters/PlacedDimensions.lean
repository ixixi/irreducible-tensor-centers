module

public import IrreducibleTensorCenters.FixedRanks
public import IrreducibleTensorCenters.DimensionUnion
public import IrreducibleTensorCenters.ThreeMatrix

/-! # Both columns of the dimension table after arbitrary placements -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module Finset Function
open scoped ENat
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

/-- A single embedding and a single translate are used for both dimensions.
Each old axis can be placed in any independent columns of its new factor.
Every remaining factor is an arbitrary fixed nonzero vector. -/
def PlacedDimensions (S : Set (Arr n K)) (d : WithBot ℕ∞) (r : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ}
    (e : ι ↪ κ) (v : (j : κ) → Fin (m j) → K)
    (A : (i : ι) → Matrix (Fin (m (e i))) (Fin (n i)) K) (D : Arr m K),
    (∀ j ∉ Set.range e, v j ≠ 0) → (∀ i, Injective (A i).mulVec) →
    let F := fun x => FixedInsertion.insertFactors e v (axisMap (Equiv.refl ι) A x) - D
    familyDim id (F '' S) = d ∧ finrank K (diffSpan K (F '' S)) = r

theorem placed_dimensions {S : Set (Arr n K)} (hne : S.Nonempty)
    {d : WithBot ℕ∞} {r : ℕ}
    (h : familyDim id S = d ∧ finrank K (diffSpan K S) = r) : PlacedDimensions S d r := by
  intro κ _ _ m e v A D hv ha F
  let L : Arr n K →ₗ[K] Arr m K :=
    (FixedInsertion.insertFactors e v).comp (axisMap (Equiv.refl ι) A)
  have inj : Injective L := (FixedInsertion.injective e v hv).comp
    (axisMap_injective (Equiv.refl ι) A ha)
  have eq : F '' S = (fun x => x-D) '' (L '' S) := by rw [Set.image_image]; rfl
  constructor
  · have hd := dim_affine_injective hne L (-D) (fun x _ hx => inj (hx.trans (map_zero L).symm))
    simpa only [F,L,LinearMap.comp_apply,sub_eq_add_neg] using hd.trans h.1
  · rw [eq,diffSpan_translate,diffSpan_image]
    exact (Submodule.equivMapOfInjective L inj (diffSpan K S)).finrank_eq.symm.trans h.2

variable [Infinite K]

theorem placed_tangent {W : Submodule K (Arr n K)} (h : IsTangent W) :
    PlacedDimensions (↑W : Set (Arr n K)) ((1 + ∑ i, (n i - 1) : ℕ) : WithBot ℕ∞)
      (1 + ∑ i, (n i - 1)) :=
  placed_dimensions ⟨0,W.zero_mem⟩ (tangent_dimensions h)

theorem LowBlock.placed_pair (K : Type) [Field K] [Infinite K] (B : LowBlock.BoxSet n)
    {i j : ι} (ne : i ≠ j) (hi : (B i).card = univ.sup n) (hj : (B j).card = 2)
    (ht : ∀ r, r ≠ i → r ≠ j → (B r).card = 1) :
    PlacedDimensions (↑(full K B) : Set (Arr n K))
      ((2 * univ.sup n : ℕ) : WithBot ℕ∞) (2 * univ.sup n) :=
  placed_dimensions ⟨0,(full K B).zero_mem⟩ (pair_dimensions K B ne hi hj ht)

theorem LowBlock.placed_triple (K : Type) [Field K] [Infinite K] (B : LowBlock.BoxSet n)
    {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : (B i).card = 2) (hj : (B j).card = 2) (hk : (B k).card = 2)
    (ht : ∀ r, r ≠ i → r ≠ j → r ≠ k → (B r).card = 1) :
    PlacedDimensions (↑(full K B) : Set (Arr n K)) 8 8 :=
  placed_dimensions ⟨0,(full K B).zero_mem⟩ (triple_dimensions K B ij ik jk hi hj hk ht)

theorem ProductCone.placed_product (K : Type) [Field K] [Infinite K] [∀ i, NeZero (n i)]
    (i j k : ι) (v : Fin (n j)) (w : Fin (n k)) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (hv : v ≠ 0) (hw : w ≠ 0) (hi : n i = univ.sup n) :
    PlacedDimensions (family i j k v w K) ((univ.sup n + 3 : ℕ) : WithBot ℕ∞)
      (4 * univ.sup n) := by
  rw [← hi]
  exact placed_dimensions (irred i j k v w).1 (dimensions i j k v w K ij ik jk hv hw)

theorem FourChart.placed_model (K : Type) [Field K] [Infinite K] :
    PlacedDimensions (model K) 3 9 :=
  placed_dimensions (model_irred K).1 (dimensions K)

theorem ThreeChart.placed_family (K : Type) [Field K] [Infinite K] :
    PlacedDimensions (family K) 3 9 :=
  placed_dimensions irred.1 (family_dimensions K)

end IrreducibleTensorCenters
