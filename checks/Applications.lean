module

import IrreducibleTensorCenters
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Applications over algebraically closed fields and tests for arbitrary subfamilies. -/

open IrreducibleTensorCenters

variable {K ι : Type} [Field K] [IsAlgClosed K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}
variable (hi : Irred id S) (hb : ConditionB S) (hI : Detects S I)
variable (hW : HighRank S) (he : 5 ≤ (active S).card) (hc : ¬ ∃ D, IsCenter S D)
variable (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)

#synth Infinite K
#check (exceptional hi hb hI hc : Exceptional S I)
#check (common_center hi hb hW he : ∃! D, IsCenter S D)
#check (affine_maximum K hd hn :
    IsGreatest {k : ℕ | ∃ T : Set (Arr n K), Candidate T ∧ Module.finrank K (diffSpan K T) = k}
      (affineCap n))

#check (center_iff_highRank hi hb he : (∃ D, IsCenter S D) ↔ HighRank S)
#check (extremal_affine_types hd hn hi :
    (Candidate S ∧ Module.finrank K (diffSpan K S) = affineCap n) ↔ ExtremalTypes S)
#check (lowRank_maximum K hd hn :
    IsGreatest {k : ℕ | ∃ W : Submodule K (Arr n K), LowRank W ∧ Module.finrank K W = k}
      (lowCap n))
#check (dimension_maxima K hd hn :
    IsGreatest {r | ∃ T : Set (Arr n K), Candidate T ∧ familyDim id T = r} (lowCap n : ℕ) ∧
    IsGreatest {r | ∃ T : Set (Arr n K), Irred id T ∧ ConditionB T ∧ familyDim id T = r}
      (lowCap n : ℕ))
#check (dim_noncentered_eq hd hn (show Candidate S from ⟨hi,hb,hc⟩) :
    familyDim id S = (lowCap n : ℕ) ↔
      Module.finrank K (diffSpan K S) = lowCap n ∧ LowRank (diffSpan K S) ∧
        ∀ a ∈ S, zClosure S = {x | x-a ∈ diffSpan K S})

section
open IrreducibleTensorCenters.FourChart

variable {F : Type} [Field F]
variable {R : Set (Arr n F)} (e : Fin 4 ↪ ι)
variable (L : (i : ι) → Matrix (Fin (n i)) (Fin 2) F) (D : Arr n F)
variable (hs : R ⊆ (fun x => insertAxes e L x - D) '' model F)
variable (p : FourChart.A F) (hp : p ∈ model F)

#check (transformed_condition e L D hs : ConditionB R)
#check (model_condition_subset (Set.singleton_subset_iff.mpr hp) : ConditionB {p})

variable [Infinite F] (hR : Module.finrank F (diffSpan F R) = 9)
variable (hL : ∀ i ∈ Set.range e, LinearIndependent F (L i).col)
variable (hV : ∀ i ∉ Set.range e, (L i).col 0 ≠ 0)
variable (h4 : IsFour R)

#check (IsFour.no_center h4 hR : ¬ ∃ C, IsCenter R C)
#check ((transformed_converse e L D hL hV hs hR).2.1 : ¬ ∃ C, IsCenter R C)
#check ((model_subfamily (show model F ⊆ model F from fun _ h => h) (model_dim F).ge).2 :
  ¬ ∃ C, IsCenter (model F) C)

end

#check (extremal_coordinate_types hd hn hi :
    (Candidate S ∧ Module.finrank K (diffSpan K S) = affineCap n) ↔ CoordinateTypes S)

section
variable {F : Type} [Field F] {T : Set (Arr n F)} (C : ProductFrame n F)
variable {D : Arr n F} (hs : C.contains T D) (hh : diffSpan F T = C.block.range)
#check (C.spanning_properties hs hh :
    ConditionB T ∧ (∃ x ∈ diffSpan F T, (flat {C.i} x).rank = 3) ∧
      (∀ Z, (∀ x ∈ T, (flat {C.i} (x-D) - Z).rank ≤ 1) ↔ Z = 0))
#check ProductFrame.point_rank
#check FixedInsertion.transport
#check four_reconstruct
#check FourChart.Eight.family_subset_model
#check FourChart.Seven.seven_obstruction
#check placed_tangent
#check LowBlock.placed_pair
#check LowBlock.placed_triple
#check ProductCone.placed_product
#check FourChart.placed_model
#check ThreeChart.placed_family
#check ThreeChart.matrix_dimensions
#check (ProductCone.placed_product (n:=fun _ : Fin 3 => 2) K 0 1 2 1 1
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) :
  PlacedDimensions (ProductCone.family (n:=fun _ : Fin 3 => 2) 0 1 2 1 1 K) 5 8)
end

#check product_example_exact K hd hn
#check FourChart.binary_comparison K
