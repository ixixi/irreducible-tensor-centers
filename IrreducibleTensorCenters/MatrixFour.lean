module

public import IrreducibleTensorCenters.MatrixDet
public import IrreducibleTensorCenters.Geometry

/-! # The four binary factors: normalized symmetric squares -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.Two

open Matrix Module Submodule

variable {K : Type} [Field K]

def square (P : M K) : Matrix Ix Ix K :=
  Matrix.of (fun a b => (P.det)⁻¹ * (P a.1 a.2 * P b.1 b.2))

def squares (K : Type) [Field K] := square '' {P : M K | P.det ≠ 0}

/-- Clear the denominator after subtracting the normalized identity. -/
def direction (P : M K) : Matrix Ix Ix K :=
  Matrix.of (fun a b => P a.1 a.2 * P b.1 b.2 - P.det * square (1 : M K) a b)

theorem direction_mem_of_det (P : M K) (hp : P.det ≠ 0) :
    direction P ∈ diffSpan K (squares K) := by
  have h : direction P = P.det • (square P - square (1 : M K)) := by
    ext a b
    simp only [direction, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [mul_sub]
    congr 1
    simp [square, ← mul_assoc,hp]
  rw [h]
  apply Submodule.smul_mem
  exact sub_mem_diffSpan K ⟨P,hp,rfl⟩ ⟨1,by simp,rfl⟩

theorem poly_pairing (L : Module.Dual K (Matrix Ix Ix K)) :
    PolyFn id (fun v : Ix → K => L (direction (Matrix.of fun i j => v (i,j)))) := by
  have eq (X : Matrix Ix Ix K) :
      L X = ∑ a, ∑ b, X a b * L (Matrix.single a b 1) := by
    conv_lhs => rw [X.matrix_eq_sum_single]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  conv => arg 2; ext v; rw [eq]
  apply PolyFn.sum
  intro a _
  apply PolyFn.sum
  intro b _
  apply PolyFn.mul _ (.const _)
  simp only [direction,Matrix.of_apply,det_fin_two]
  exact ((PolyFn.var a).mul (.var b)).sub
    ((((PolyFn.var (0,0)).mul (.var (1,1))).sub ((PolyFn.var (0,1)).mul (.var (1,0)))).mul
      (.const _))

/-- Density is used only after clearing the denominator. -/
theorem direction_mem [Infinite K] (P : M K) :
    direction P ∈ diffSpan K (squares K) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  by_contra hn
  have hdet : PolyFn id (fun v : Ix → K => (Matrix.of fun i j => v (i,j)).det) := by
    simp only [det_fin_two,Matrix.of_apply]
    exact ((PolyFn.var (0,0)).mul (.var (1,1))).sub ((PolyFn.var (0,1)).mul (.var (1,0)))
  have h1 : (1 : M K).det ≠ 0 := by simp
  obtain ⟨v,_,hv,hl⟩ := (Irred.univ K Ix).meet hdet (poly_pairing L)
    ⟨fun a => (1 : M K) a.1 a.2, Set.mem_univ _, h1⟩
    ⟨fun a => P a.1 a.2, Set.mem_univ _, hn⟩
  exact hl ((Submodule.mem_dualAnnihilator _).mp hL _ (direction_mem_of_det _ hv))

/-- Four coordinate squares and five pair sums; the omitted pair is (00,11). -/
def samples (K : Type) [Field K] : Fin 9 → M K :=
  ![!![1,0;0,0], !![0,1;0,0], !![0,0;1,0], !![0,0;0,1],
    !![1,1;0,0], !![1,0;1,0], !![0,1;1,0], !![0,1;0,1], !![0,0;1,1]]

theorem square_identity (K : Type) [Field K] [Infinite K] :
    (1 : Matrix Ix Ix K) ∈ diffSpan K (squares K) := by
  have he : (1 : Matrix Ix Ix K) = direction (samples K 0) + direction (samples K 1) +
      direction (samples K 2) + direction (samples K 3) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [direction,samples,Matrix.det_fin_two]
  rw [he]
  exact add_mem (add_mem (add_mem (direction_mem _) (direction_mem _)) (direction_mem _))
    (direction_mem _)

set_option maxHeartbeats 900000 in
theorem samples_independent (K : Type) [Field K] :
    LinearIndependent K (fun i => direction (samples K i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have eq (a b : Ix) := congrArg (fun X : Matrix Ix Ix K => X a b) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    direction,Matrix.of_apply, Fin.sum_univ_succ, Matrix.zero_apply] at eq
  have h4 := eq (0,0) (0,1)
  have h5 := eq (0,0) (1,0)
  have h6 := eq (0,1) (1,0)
  have h7 := eq (0,1) (1,1)
  have h8 := eq (1,0) (1,1)
  simp [samples,Matrix.det_fin_two,square,Matrix.one_apply] at h4 h5 h6 h7 h8
  have h0 := eq (0,0) (0,0)
  have h1 := eq (0,1) (0,1)
  have h2 := eq (1,0) (1,0)
  have h3 := eq (1,1) (1,1)
  simp [h4,h5,h6,h7,h8,samples,Matrix.det_fin_two,square,Matrix.one_apply] at h0 h1 h2 h3
  intro i
  fin_cases i <;> assumption

theorem square_lower (K : Type) [Field K] [Infinite K] :
    9 ≤ Module.finrank K (diffSpan K (squares K)) := by
  rw [← Fintype.card_fin 9,← finrank_span_eq_card (samples_independent K)]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact direction_mem _

end IrreducibleTensorCenters.Two
end
end
