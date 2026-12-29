module

public import IrreducibleTensorCenters.MatrixSylvester

/-! # Determinant and trace constraints for crossed flattenings -/

@[expose] public section
namespace IrreducibleTensorCenters.Two

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {A B : M K}

theorem syl_iff : (syl A B).rank ≤ 2 ↔
    (1 : M K) ⊗ₖ (B * defect A B) = A.adjugate ⊗ₖ defect A B := by
  rw [rank_iff_signedMinor,← sub_eq_zero]
  simp only [syl_cofactor]
  exact ⟨fun h => Matrix.ext h, fun h i j => by rw [h]; rfl⟩

theorem syl_of_eq (hd : A.det = B.det) (ht : A.trace = B.trace) :
    (syl A B).rank ≤ 2 := by
  rw [syl_iff]
  have he : defect A B = 0 := by simp [defect,hd,ht]
  rw [he, Matrix.mul_zero]
  simp

theorem scalar_of_adj {t : K} (h : A.adjugate = t • (1 : M K)) : A = t • (1 : M K) := by
  have he := congrArg Matrix.adjugate h
  rw [adjugate_adjugate _ (by decide),adjugate_smul,adjugate_one] at he
  simpa using he

theorem equal_blocks (h : (syl A B).rank ≤ 2) :
    B * defect A B = A.adjugate 0 0 • defect A B := by
  ext i j
  have he := congrArg (fun X : Matrix Ix Ix K => X (0,i) (0,j)) (syl_iff.mp h)
  simpa using he

theorem scalar_of_defect (h : (syl A B).rank ≤ 2) (hn : defect A B ≠ 0) :
    A = A.adjugate 0 0 • (1 : M K) := by
  have hex : ∃ i j, defect A B i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext hz)
  obtain ⟨i,j,hij⟩ := hex
  apply scalar_of_adj
  ext a b
  apply mul_right_cancel₀ hij
  have he := congrArg (fun X : Matrix Ix Ix K => X (a,i) (b,j)) (syl_iff.mp h)
  change (1 : M K) a b * (B * defect A B) i j =
    A.adjugate a b * defect A B i j at he
  rw [← he,equal_blocks h,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

/-- If neither factor is scalar, the two characteristic polynomials coincide. -/
theorem syl_nonscalar (ha : ¬ ∃ c : K, A = c • (1 : M K))
    (hb : ¬ ∃ c : K, B = c • (1 : M K)) (h : (syl A B).rank ≤ 2) :
    A.det = B.det ∧ A.trace = B.trace := by
  have he : defect A B = 0 := by
    by_contra hn
    exact ha ⟨_,scalar_of_defect h hn⟩
  unfold defect at he
  have ht : B.trace - A.trace = 0 := by
    by_contra hn
    have hu := eq_neg_of_add_eq_zero_right he
    have hv := congrArg (fun X : M K => (B.trace - A.trace)⁻¹ • X) hu
    simp only [inv_smul_smul₀ hn, ← neg_smul,smul_smul] at hv
    exact hb ⟨_,scalar_of_adj hv⟩
  rw [ht,zero_smul,add_zero] at he
  refine ⟨?_,(sub_eq_zero.mp ht).symm⟩
  have := congrArg (fun X : M K => X 0 0) he
  simpa [sub_eq_zero] using this

/-- With equal nonzero determinants, no nonproportionality hypothesis is needed
to compare the traces. -/
theorem syl_trace (hd : A.det = B.det) (hb : B.det ≠ 0) (h : (syl A B).rank ≤ 2) :
    A.trace = B.trace := by
  by_contra hn
  let s := B.trace - A.trace
  have hs : s ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have he : defect A B = s • B.adjugate := by simp [defect,hd,s]
  have hC : defect A B * B = (s * B.det) • (1 : M K) := by
    rw [he, Matrix.smul_mul,adjugate_mul,smul_smul]
  have hsb := mul_ne_zero hs hb
  have ha := scalar_of_defect h (by
    intro hz
    rw [hz,Matrix.zero_mul] at hC
    have h0 := congrArg (fun X : M K => X 0 0) hC
    exact hsb (by simpa using h0.symm))
  have heq := congrArg (fun X : M K => X * B) (equal_blocks h)
  change B * defect A B * B = (A.adjugate 0 0 • defect A B) * B at heq
  rw [Matrix.mul_assoc,Matrix.smul_mul,hC,Matrix.mul_smul,Matrix.mul_one,smul_comm] at heq
  have hB : B = A.adjugate 0 0 • (1 : M K) := smul_right_injective _ hsb heq
  exact hn (congrArg Matrix.trace (ha.trans hB.symm))

end IrreducibleTensorCenters.Two
end
