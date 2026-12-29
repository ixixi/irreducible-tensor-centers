module

public import IrreducibleTensorCenters.ModelRank
public import IrreducibleTensorCenters.MatrixMinors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A chart for the rank-one matrix cone -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.RankOne

open Matrix
variable {m n : ℕ} {K : Type} [Field K]

abbrev Index (r : Fin m) (s : Fin n) :=
  Option ({i : Fin m // i ≠ r} ⊕ {j : Fin n // j ≠ s})

theorem card (r : Fin m) (s : Fin n) : Fintype.card (Index r s) = (m-1)+(n-1)+1 := by
  rw [Fintype.card_option,Fintype.card_sum,
    Fintype.card_subtype_compl (fun i => i = r),Fintype.card_subtype_compl (fun j => j = s)]
  simp

def entry (r : Fin m) (s : Fin n) : Index r s → Fin m × Fin n
  | none => (r,s)
  | some (.inl i) => (i.val,s)
  | some (.inr j) => (r,j.val)

def left (r : Fin m) (s : Fin n) (z : Index r s → K) (i : Fin m) :=
  if h : i = r then 1 else z (some (.inl ⟨i,h⟩))

def right (r : Fin m) (s : Fin n) (z : Index r s → K) (j : Fin n) :=
  if h : j = s then 1 else z (some (.inr ⟨j,h⟩))

def point (r : Fin m) (s : Fin n) (z : Index r s → K) : Matrix (Fin m) (Fin n) K :=
  vecMulVec (fun i => z none * left r s z i) (right r s z)

theorem poly (r : Fin m) (s : Fin n) (ij : Fin m × Fin n) :
    PolyFn id (fun z : Index r s → K => matrixCoords (point r s z) ij) := by
  change PolyFn id (fun z : Index r s → K => z none * left r s z ij.1 * right r s z ij.2)
  apply PolyFn.mul
  · apply (PolyFn.var none).mul
    by_cases h : ij.1 = r
    · simp only [left,dite_eq_left h]; exact .const _
    simp only [left,dite_eq_right h]
    exact PolyFn.var (coord := (id : (Index r s → K) → _)) (some (.inl ⟨ij.1,h⟩))
  · by_cases h : ij.2 = s
    · simp only [right,dite_eq_left h]; exact .const _
    simp only [right,dite_eq_right h]
    exact PolyFn.var (coord := (id : (Index r s → K) → _)) (some (.inr ⟨ij.2,h⟩))

theorem mem (r : Fin m) (s : Fin n) (z : Index r s → K) :
    point r s z ∈ rankCone K m n 1 := rank_vecMulVec_le _ _

theorem base (r : Fin m) (s : Fin n) (z : Index r s → K) : point r s z r s = z none := by
  simp [point,left,right,vecMulVec_apply]

theorem represent (r : Fin m) (s : Fin n) {X : Matrix (Fin m) (Fin n) K}
    (h : X ∈ rankCone K m n 1) (hx : X r s ≠ 0) : ∃ z, point r s z = X := by
  let z : Index r s → K := fun p =>
    p.elim (X r s) (fun q => matrixCoords X (entry r s (some q)) / X r s)
  have a (i) : left r s z i = X i s / X r s := by
    by_cases hi : i = r
    · subst i; simp [left,hx]
    · simp [left,z,hi,matrixCoords,entry]
  have b (j) : right r s z j = X r j / X r s := by
    by_cases hj : j = s
    · subst j; simp [right,hx]
    · simp [right,z,hj,matrixCoords,entry]
  refine ⟨z,?_⟩
  ext i j
  have e := (rank_le_iff_minors _ 1).mp h ![i,r] ![j,s]
  rw [det_fin_two,sub_eq_zero] at e
  change X i j * X r s = X i s * X r j at e
  change X r s * left r s z i * right r s z j = _
  rw [a,b,mul_div_cancel₀ _ hx,← mul_div_assoc,← e,mul_div_cancel_right₀ _ hx]

theorem prescribe (r : Fin m) (s : Fin n) (f : Index r s → K) (hf : f none ≠ 0) :
    ∃ X ∈ rankCone K m n 1, X r s ≠ 0 ∧ ∀ p, matrixCoords X (entry r s p) = f p := by
  let z : Index r s → K := fun p => p.elim (f none) (fun q => f (some q) / f none)
  refine ⟨point r s z,mem r s z,by rw [base];exact hf,?_⟩
  rintro (_ | ⟨i,hi⟩ | ⟨j,hj⟩)
  · exact base r s z
  · simp [matrixCoords,point,entry,vecMulVec_apply,left,right,hi,z]
    exact mul_div_cancel₀ _ hf
  · simp [matrixCoords,point,entry,vecMulVec_apply,left,right,hj,z]
    exact mul_div_cancel₀ _ hf

end IrreducibleTensorCenters.RankOne
