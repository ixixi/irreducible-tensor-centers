module

public import IrreducibleTensorCenters.ModelExceptional
import Mathlib.Tactic.Ring

/-! # Reading the alternating chart as a family of matrices -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.ThreeChart
open Matrix Module Submodule Finset
variable {K : Type} [Field K]

theorem num_monomials (v : Fin 3 → K) :
    let Y := num v
    ![-Y 1 2,-Y 2 0,-Y 2 2,Y 1 0-Y 2 2,Y 1 1,Y 0 0,
        2 * Y 2 2-Y 1 0-Y 0 1,Y 2 1+Y 1 2,Y 0 2+Y 2 0] =
      ![v 0,v 1,v 0*v 1,v 2,v 0^2,v 1^2,v 2^2,v 0*v 2,v 1*v 2] := by
  funext i
  fin_cases i <;> simp [num]
  ring

def readEquiv (K : Type) [Field K] : A K ≃ₗ[K] Mat K where
  toFun := read
  invFun := block
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun w => congrArg x (cell_eq w).symm
  right_inv _ := rfl

theorem cut_bound (x : A K) (I : Finset Bool) :
    (flat I x).rank ≤ max 1 (read x).rank := by
  have he : (flat ∅ x).rank ≤ max 1 (read x).rank := by
    have eq : flat ∅ x = vecMulVec 1 x := by
      ext a b
      simp [vecMulVec_apply,show splice ∅ a b = b by funext i;simp [splice]]
    rw [eq]
    exact le_max_of_le_left (rank_vecMulVec_le _ _)
  rcases (by decide : ∀ J : Finset Bool, J = ∅ ∨ J = {false} ∨ Jᶜ = ∅ ∨ Jᶜ = {false}) I
    with h|h|h|h
  · rw [h];exact he
  · rw [h,bound];exact le_max_right _ _
  · rw [← rank_transpose,← flat_compl,h];exact he
  · rw [← rank_transpose,← flat_compl,h,bound];exact le_max_right _ _

theorem matrix_center_iff (S : Set (A K)) (H : Mat K) :
    (∀ X ∈ read '' S, (X-H).rank ≤ 1) ↔ IsCenter S (block H) := by
  constructor
  · intro h x hx I
    refine (cut_bound _ _).trans (max_le le_rfl ?_)
    exact h _ (Set.mem_image_of_mem _ hx)
  · rintro h _ ⟨x,hx,rfl⟩
    have t := h x hx {false}
    rw [bound] at t
    exact t

theorem rank_le_three (x : A K) (I : Finset Bool) : (flat I x).rank ≤ 3 :=
  (cut_bound x I).trans (max_le (by decide)
    ((read x).rank_le_card_width.trans_eq (Fintype.card_fin 3)))

theorem no_matrix_center [Infinite K] :
    ¬ ∃ H : Mat K, ∀ X ∈ read '' family K, (X-H).rank ≤ 1 := by
  rintro ⟨H,hH⟩
  exact no_center ⟨block H,(matrix_center_iff _ H).mp hH⟩

theorem rho_eq_three [Infinite K] :
    (∀ w ∈ diffSpan K (family K), ∀ I, (flat I w).rank ≤ 3) ∧
    (∃ w ∈ diffSpan K (family K), (flat {false} w).rank = 3) := by
  refine ⟨fun w _ => rank_le_three w,block 1,by rw [full_span];exact mem_top,?_⟩
  rw [bound,show read (block (1 : Mat K)) = 1 from rfl,rank_one,Fintype.card_fin]

theorem matrix_irred [Infinite K] : Irred matrixCoords (read '' family K) :=
  irred.image (F := read) (fun ij => .var (cell ij.1 ij.2))

theorem matrix_span [Infinite K] : diffSpan K (read '' family K) = ⊤ := by
  change diffSpan K ((readEquiv K).toLinearMap '' family K) = ⊤
  rw [diffSpan_image,full_span,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (readEquiv K).surjective

theorem matrix_example [Infinite K] :
    MatrixIrred (read '' family K) ∧ diffSpan K (read '' family K) = ⊤ ∧
    (∀ X ∈ read '' family K, ∀ Y ∈ read '' family K, (X-Y).rank ≤ 2) ∧
    ¬ ∃ H : Mat K, ∀ X ∈ read '' family K, (X-H).rank ≤ 1 := by
  refine ⟨matrix_irred,matrix_span,?_,no_matrix_center⟩
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact rank_diff hu hv

theorem family_dimensions (K : Type) [Field K] [Infinite K] :
    familyDim id (family K) = 3 ∧ finrank K (diffSpan K (family K)) = 9 :=
  ⟨familyDim_eq K,(realize_three_three K).2.2.2⟩

theorem matrix_dimensions (K : Type) [Field K] [Infinite K] :
    familyDim matrixCoords (read '' family K) = 3 ∧
    finrank K (diffSpan K (read '' family K)) = 9 := by
  have he : block '' (read '' family K) = family K := by
    rw [Set.image_image]
    simpa only [Set.image_id] using Set.image_congr
      (s := family K) (f := fun x => block (read x)) (g := id)
      (fun x _ => (readEquiv K).left_inv x)
  obtain ⟨hd,hh⟩ := family_dimensions K
  constructor
  · have hu := (irred (K := K)).dim_poly_le (coord' := matrixCoords) read
      (fun ij => .var (cell ij.1 ij.2))
    have hl := (matrix_irred (K := K)).dim_poly_le (coord' := id) block
      (fun w => .var (w false,w true))
    rw [he,hd] at hl
    exact le_antisymm (hu.trans_eq hd) hl
  · change finrank K (diffSpan K ((readEquiv K).toLinearMap '' family K)) = 9
    rw [diffSpan_image,← (equivMapOfInjective (readEquiv K).toLinearMap
      (readEquiv K).injective (diffSpan K (family K))).finrank_eq,hh]

end IrreducibleTensorCenters.ThreeChart
