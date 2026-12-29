module

public import IrreducibleTensorCenters.AxisEquivalence
public import IrreducibleTensorCenters.Seven
public import IrreducibleTensorCenters.RealizeFourChart

/-! # The seven-dimensional example under arbitrary changes of coordinates -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FourChart
open Matrix Module Submodule Two Finset
variable {K : Type} [Field K]

def readPair (v : A K) (a b : Ix) : K := v (cell a.1 a.2 b.1 b.2)

omit [Field K] in
theorem readPair_word (v : A K) (x : Word shape) :
    readPair v (x 0,x 1) (x 2,x 3) = v x :=
  congrArg v (cell_eq x).symm

theorem cut_rank_le_four (v : A K) : (flat cut v).rank ≤ 4 := by
  let Z := Matrix.of (readPair v)
  let r := fun x : Word shape => (x 0,x 1)
  let c := fun x : Word shape => (x 2,x 3)
  have e : flat cut v = Z.submatrix r c := by
    ext x y
    apply congrArg v
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact (rank_submatrix_le Z r c).trans (Z.rank_le_card_width.trans (by decide))

theorem model_rank_four (K : Type) [Field K] [Infinite K] :
    ∃ z ∈ diffSpan K (model K), (flat cut z).rank = 4 := by
  obtain ⟨z,hz,h⟩ := model_rank K
  exact ⟨z,hz,le_antisymm (cut_rank_le_four z) h⟩

theorem model_direction_symm {v : A K} (hv : v ∈ diffSpan K (model K)) (a b : Ix) :
    readPair v a b = readPair v b a := by
  rw [model,diffSpan_image] at hv
  obtain ⟨Z,hZ,rfl⟩ := hv
  obtain ⟨X,rfl⟩ := squares_direction_le K hZ
  exact symPull_symm X a b

/-- Two symmetric matrices with a common left factor are proportional if one is nonzero.
The cross-multiplied identity also covers zero. -/
theorem symmetric_exchange {z w : A K}
    (hz : z ∈ diffSpan K (model K)) (hw : w ∈ diffSpan K (model K))
    (h : ∀ a b c d, readPair z a b * readPair w c d = readPair z c b * readPair w a d)
    (v : Word shape) : z v • w = w v • z := by
  have sz := model_direction_symm hz
  have sw := model_direction_symm hw
  funext x
  change z v * w x = w v * z x
  rw [← readPair_word z v,← readPair_word w x,← readPair_word w v,← readPair_word z x]
  rw [sz,h,sz (x 0,x 1),sw (v 2,v 3),h,sz (x 2,x 3),mul_comm]

namespace Seven

variable (σ : Equiv.Perm (Fin 4)) (U : Fin 4 → M K)

theorem transformed_unit (p : Word shape) (a b : Ix) :
    readPair (axisMap (n := shape) (m := shape) σ U (Pi.single p (1 : K))) a b =
      (U 0 a.1 (p (σ 0)) * U 1 a.2 (p (σ 1))) *
      (U 2 b.1 (p (σ 2)) * U 3 b.2 (p (σ 3))) := by
  simp [readPair,axisMap,Pi.single_apply,Fin.prod_univ_four,cell,mul_assoc]

theorem transformed_exchange (a b c d : Ix) :
    let F := axisMap (n := shape) (m := shape) σ U
    let z := F (Pi.single (0 : Word shape) 1)
    let w := F (Pi.single (unit (σ 2)) 1)
    readPair z a b * readPair w c d = readPair z c b * readPair w a d := by
  dsimp only
  simp only [transformed_unit,unit,σ.injective.eq_iff,Pi.zero_apply]
  norm_num
  ring

theorem not_axis_model [Infinite K] (hU : ∀ j, IsUnit (U j)) (D : A K) :
    ¬ (fun w : A K => axisMap (n := shape) (m := shape) σ U w - D) '' family K ⊆ model K := by
  intro h
  let F := axisMap (n := shape) (m := shape) σ U
  have hf : Function.Injective F := axisMap_injective (n := shape) (m := shape) σ U
    (fun j => mulVec_injective_of_isUnit (hU j))
  have hm (x : A K) (hx : x ∈ diffSpan K (family K)) : F x ∈ diffSpan K (model K) := by
    have le : diffSpan K ((fun w : A K => F w - D) '' family K) ≤ diffSpan K (model K) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact sub_mem_diffSpan K (h hx) (h hy)
    apply le
    unfold F
    rw [diffSpan_axisMap]
    exact ⟨x,hx,rfl⟩
  let z : A K := Pi.single 0 1
  let w : A K := Pi.single (unit (σ 2)) 1
  obtain ⟨hz,hw⟩ := spikes (K := K) (σ 2)
  have he : unit (σ 2) ≠ 0 := fun ht => by simpa [unit] using congrFun ht (σ 2)
  have hz0 : F z ≠ 0 := by
    intro e
    have ht : z = 0 := hf (e.trans (map_zero F).symm)
    simpa [z] using congrFun ht 0
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hz0
  have eq : F z v • w = F w v • z := by
    apply hf
    rw [map_smul,map_smul]
    exact symmetric_exchange (hm z hz) (hm w hw) (transformed_exchange σ U) v
  have t := congrFun eq (unit (σ 2))
  apply hv
  simpa [z,w,he] using t

theorem seven_obstruction [Infinite K] :
    Candidate (family K) ∧ Detects (family K) cut ∧ (active (family K)).card = 4 ∧
    finrank K (diffSpan K (family K)) = 7 ∧
      ∀ (τ : Equiv.Perm (Fin 4)) (V : Fin 4 → M K), (∀ j, IsUnit (V j)) →
      ∀ D : A K, ¬ (fun w : A K => axisMap (n := shape) (m := shape) τ V w - D) '' family K ⊆ model K :=
  ⟨cand,detect,active_four,dim,fun σ U => not_axis_model σ U⟩

end Seven
end IrreducibleTensorCenters.FourChart
