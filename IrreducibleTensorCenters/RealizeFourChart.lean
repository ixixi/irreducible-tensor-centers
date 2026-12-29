module

public import IrreducibleTensorCenters.SevenSetup

/-! # The full normalized four-axis model -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FourChart
open Matrix Module Submodule Two
variable {K : Type} [Field K]

def pack : Matrix Ix Ix K →ₗ[K] A K where
  toFun X := fun w => X (w 0,w 1) (w 2,w 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def model (K : Type) [Field K] : Set (A K) := pack '' squares K

theorem pack_injective : Function.Injective (pack (K := K)) := by
  intro X Y e
  ext i j
  exact congrFun e (cell i.1 i.2 j.1 j.2)

theorem pack_square (P : M K) : pack (square P) = pair P (P.det⁻¹ • P) := by
  funext w
  change P.det⁻¹ * (P (w 0) (w 1) * P (w 2) (w 3)) = _
  simp only [pair,Matrix.smul_apply,smul_eq_mul]
  ring

theorem model_eq (K : Type) [Field K] : model K = Binary.family 0 1 2 3 shape K := by
  unfold model squares Binary.family
  rw [Set.image_image]
  apply Set.image_congr
  intro P _
  funext w
  have hv : Box.valid (Binary.accept 0 1 2 3) w := by
    intro i
    exact ⟨(w i).isLt,by fin_cases i <;> simp⟩
  have hb (i : Fin 4) : Binary.bit i w = w i := by
    unfold Binary.bit
    generalize w i = v
    fin_cases v <;> rfl
  simp only [Binary.point,ite_eq_left hv,hb]
  rfl

theorem model_condition (K : Type) [Field K] : ConditionB (model K) := by
  rw [model_eq]
  exact Binary.cond 0 1 2 3 (fun _ => le_rfl)

variable [Infinite K]

theorem model_irred (K : Type) [Field K] [Infinite K] : Irred id (model K) := by
  rw [model_eq]
  exact Binary.irred 0 1 2 3

theorem model_dim (K : Type) [Field K] [Infinite K] :
    finrank K (diffSpan K (model K)) = 9 := by
  rw [model,diffSpan_image,← (equivMapOfInjective pack pack_injective _).finrank_eq,squares_dim]

theorem model_rank (K : Type) [Field K] [Infinite K] :
    ∃ z ∈ diffSpan K (model K), 4 ≤ (flat cut z).rank := by
  refine ⟨pack (1 : Matrix Ix Ix K),?_,?_⟩
  · rw [model,diffSpan_image]
    exact ⟨_,square_identity K,rfl⟩
  let f := fun a : Ix => cell a.1 a.2 a.1 a.2
  have e : (flat cut (pack (1 : Matrix Ix Ix K))).submatrix f f = 1 := by
    ext a b;rfl
  have t := rank_submatrix_le (flat cut (pack (1 : Matrix Ix Ix K))) f f
  rw [e,rank_one,show Fintype.card Ix = 4 by decide] at t
  exact t

theorem realize_four (K : Type) [Field K] [Infinite K] :
    Candidate (model K) ∧ (active (model K)).card = 4 ∧
      Detects (model K) cut ∧ finrank K (diffSpan K (model K)) = 9 := by
  obtain ⟨z,hz,t⟩ := model_rank K
  have hd : Detects (model K) cut := ⟨z,hz,by omega⟩
  have hc : Candidate (model K) := by
    refine ⟨model_irred K,model_condition K,?_⟩
    rintro ⟨D,hD⟩
    have e : D = 0 := by
      apply flat_injective cut
      apply matrixCenter_unique hd.image
      · rintro _ ⟨x,hx,rfl⟩;exact hD x hx _
      · rintro _ ⟨_,⟨_,⟨P,_,rfl⟩,rfl⟩,rfl⟩
        rw [show flat cut (0 : A K) = 0 from rfl,sub_zero,pack_square]
        exact pair_rank _ _
    subst D
    have ht := hD _ ⟨_,⟨1,det_one.trans_ne one_ne_zero,rfl⟩,rfl⟩
    rw [sub_zero,pack_square] at ht
    exact pair_nonsimple (by simp) (by simp) ht
  exact ⟨hc,four_active _ hc hd,hd,model_dim K⟩

end IrreducibleTensorCenters.FourChart
