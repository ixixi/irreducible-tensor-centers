module

public import IrreducibleTensorCenters.PlacedDimensions
public import IrreducibleTensorCenters.Dimension
public import IrreducibleTensorCenters.Maximum

/-! # The product example and the two different maxima in four binary factors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Module
open scoped ENat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem product_example_exact (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    ∃ S : Set (Arr n K), Candidate S ∧ finrank K (diffSpan K S) = 4 * univ.sup n ∧
      familyDim id S = ((univ.sup n + 3 : ℕ) : WithBot ℕ∞) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty n
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (univ.erase i).card from by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have ij := Ne.symm (mem_erase.mp hj).1
  have ik := Ne.symm (mem_erase.mp hk).1
  obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n j))
    (by rw [Fintype.card_fin]; exact hn j) 0
  obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n k))
    (by rw [Fintype.card_fin]; exact hn k) 0
  rw [eq]
  exact ⟨ProductCone.family i j k v w K, ⟨ProductCone.irred _ _ _ _ _,ProductCone.cond _ _ _ _ _,
    ProductCone.no_center _ _ _ _ _ jk hv hw⟩,
      (ProductCone.dimensions i j k v w K ij ik jk hv hw).symm⟩

namespace FourChart
open LowBlock

def threeAxes : BoxSet shape := fun i => if i = 3 then {0} else {0,1}

theorem binary_comparison (K : Type) [Field K] [Infinite K] :
    IsGreatest {h : ℕ | ∃ S : Set (A K), Candidate S ∧ finrank K (diffSpan K S) = h} 9 ∧
    IsGreatest {d | ∃ S : Set (A K), Candidate S ∧ familyDim id S = d} 8 ∧
    Candidate (model K) ∧ familyDim id (model K) = 3 ∧ finrank K (diffSpan K (model K)) = 9 ∧
    Candidate (↑(full K threeAxes) : Set (A K)) ∧
    familyDim id (↑(full K threeAxes) : Set (A K)) = 8 ∧
    finrank K (diffSpan K (↑(full K threeAxes) : Set (A K))) = 8 := by
  have hd : 3 ≤ Fintype.card (Fin 4) := by decide
  have hn : ∀ i, 2 ≤ shape i := by decide
  have h0 : ∀ i, 0 ∈ threeAxes i := by decide
  have hr : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → i ≠ 2 → threeAxes i = {0} := by decide
  have hl : LowRank (full K threeAxes) :=
    block_rank h0 hr 1 1 1 rfl (.inl rfl) (.inl rfl)
  have hc : Candidate (↑(full K threeAxes) : Set (A K)) :=
    ⟨irred_submodule _,fun _ hx _ hy => hl _ ((full K threeAxes).sub_mem hx hy),
     no_center (i:=0) (j:=1) (v:=1) (u:=1) h0 (by decide) (by decide)
       (by decide) (by decide) (by decide)⟩
  refine ⟨?_,?_,(realize_four K).1,(FourChart.dimensions K).1,(FourChart.dimensions K).2,hc,?_⟩
  · have e := affine_maximum K hd hn
    rwa [show affineCap shape = 9 by decide] at e
  · have e := (dimension_maxima K hd hn).1
    rw [show lowCap shape = 8 by decide] at e
    simpa using e
  · exact triple_dimensions (i:=0) (j:=1) (k:=2) K threeAxes (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

end FourChart
end IrreducibleTensorCenters
