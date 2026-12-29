module

public import IrreducibleTensorCenters.MatrixTools
public import IrreducibleTensorCenters.Geometry

/-! # The determinantal cone as an irreducible image on rational points -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Function

def matrixCoords {m n K : Type} (M : Matrix m n K) (ij : m × n) := M ij.1 ij.2

def rankCone (K : Type) [Field K] (m n k : ℕ) :=
  {X : Matrix (Fin m) (Fin n) K | X.rank ≤ k}

variable {m n K : Type} [Field K]

theorem rank_iff_product [Fintype m] [Fintype n] (X : Matrix m n K) (k : ℕ) :
    X.rank ≤ k ↔ ∃ A : Matrix m (Fin k) K, ∃ B : Matrix (Fin k) n K, A * B = X := by
  constructor
  · intro hx
    let b := Module.finBasis K (mCols X)
    let e := Fin.castLEEmb (show finrank K (mCols X) ≤ k by rwa [finrank_mCols])
    let g := fun i => (b i).val
    let f := Function.extend e g (fun _ => 0)
    let A : Matrix m (Fin k) K := of fun i j => f j i
    have le : mCols X ≤ LinearMap.range A.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      have eq := (mCols X).map_subtype_top
      rw [← b.span_eq,map_span] at eq
      refine eq.ge.trans (span_mono ?_)
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      refine ⟨e i,?_⟩
      change f (e i) = g i
      exact e.injective.extend_apply g _ _
    choose col hcol using fun j => LinearMap.mem_range.mp (le (col_mem_mCols X j))
    refine ⟨A,of (fun i j => col j i),?_⟩
    ext i j
    exact congrFun (hcol j) i
  · rintro ⟨A,B,rfl⟩
    exact (rank_mul_le_left _ _).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin _))

theorem matrix_univ_irred (K : Type) [Field K] [Infinite K] (m n : Type) :
    Irred matrixCoords (Set.univ : Set (Matrix m n K)) := by
  let f : (m × n → K) → Matrix m n K := fun a => of fun i j => a (i,j)
  have e : (Set.univ : Set (Matrix m n K)) = f '' Set.univ := by
    ext A
    exact ⟨fun _ => ⟨matrixCoords A,Set.mem_univ _,rfl⟩,fun _ => Set.mem_univ _⟩
  rw [e]
  exact (Irred.univ K _).image (F := f) fun i => .var i

theorem rankCone_irred (K : Type) [Field K] [Infinite K] (m n k : ℕ) :
    Irred matrixCoords (rankCone K m n k) := by
  let f := fun p : Matrix (Fin m) (Fin k) K × Matrix (Fin k) (Fin n) K => p.1 * p.2
  have e : rankCone K m n k = f '' (Set.univ ×ˢ Set.univ) := by
    ext A
    rw [rankCone,Set.mem_ofPred_eq,rank_iff_product]
    exact ⟨fun ⟨X,Y,h⟩ => ⟨(X,Y),⟨Set.mem_univ _,Set.mem_univ _⟩,h⟩,
      fun ⟨⟨X,Y⟩,_,h⟩ => ⟨X,Y,h⟩⟩
  rw [e]
  apply ((matrix_univ_irred K (Fin m) (Fin k)).prod
    (matrix_univ_irred K (Fin k) (Fin n))).image (F := f)
  intro ij
  simp only [f,matrixCoords,Matrix.mul_apply]
  exact PolyFn.sum _ fun j _ =>
    (PolyFn.var (Sum.inl (ij.1,j))).mul (.var (Sum.inr (j,ij.2)))

end IrreducibleTensorCenters
