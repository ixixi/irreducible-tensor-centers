module

public import IrreducibleTensorCenters.ModelRankOne
public import IrreducibleTensorCenters.AffineProduct
import Mathlib.Tactic.FinCases

/-! # The product family in four-column matrix coordinates -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.ProductCone
open Matrix Function
variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Field K] [∀ i, NeZero (n i)]
variable (i j k : ι) (v : Fin (n j)) (w : Fin (n k))

def threeRow (a : Fin (n i)) (b : Fin 4) : Word n :=
  update (update (Pi.single i a) j (![0,v,0,v] b)) k (![0,0,w,w] b)

def asColumn (z : Fin (n j) × Fin (n k)) : Fin 4 :=
  if z.1 = 0 then (if z.2 = 0 then 0 else 2) else (if z.2 = 0 then 1 else 3)

def readMatrix (x : Arr n K) : Matrix (Fin (n i)) (Fin 4) K :=
  Matrix.of fun a b => x (threeRow i j k v w a b)

open scoped Classical in
def putMatrix (X : Matrix (Fin (n i)) (Fin 4) K) (x : Word n) :=
  if Box.valid (allowed i j k v w) x then X (x i) (asColumn j k (x j,x k)) else 0

omit [DecidableEq ι] in
theorem put_poly (x : Word n) :
    PolyFn matrixCoords (fun X : Matrix (Fin (n i)) (Fin 4) K => putMatrix i j k v w X x) := by
  classical
  by_cases hx : Box.valid (allowed i j k v w) x
  · simp only [putMatrix,ite_eq_left hx]
    exact PolyFn.var (x i,asColumn j k (x j,x k))
  simp only [putMatrix,ite_eq_right hx]
  exact .const _

theorem read_poly (ij : Fin (n i) × Fin 4) :
    PolyFn id (fun x : Arr n K => matrixCoords (readMatrix i j k v w x) ij) :=
  PolyFn.var (threeRow i j k v w ij.1 ij.2)

theorem read_put (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hv : v ≠ 0) (hw : w ≠ 0)
    (X : Matrix (Fin (n i)) (Fin 4) K) :
    readMatrix i j k v w (putMatrix i j k v w X) = X := by
  classical
  ext a b
  let x := threeRow i j k v w a b
  have xi : x i = a := by simp [x,threeRow,ij,ik]
  have xj : x j = ![0,v,0,v] b := by simp [x,threeRow,jk]
  have xk : x k = ![0,0,w,w] b := by simp [x,threeRow]
  have valid : Box.valid (allowed i j k v w) x := by
    intro l
    refine ⟨?_,?_,?_⟩
    · by_cases r : l = i ∨ l = j ∨ l = k
      · exact r.elim .inl fun t => .inr (t.imp_right .inl)
      push Not at r
      exact .inr (.inr (.inr (by simp [x,threeRow,r.1,r.2.1,r.2.2])))
    · intro e; subst l; rw [xj]; fin_cases b <;> simp
    · intro e; subst l; rw [xk]; fin_cases b <;> simp
  change putMatrix i j k v w X x = X a b
  rw [putMatrix,ite_eq_left valid,xi,xj,xk]
  fin_cases b <;> simp [asColumn,hv,hw]

omit [DecidableEq ι] in
theorem family_as_image (K : Type) [Field K] :
    family i j k v w K = putMatrix i j k v w '' rankCone K (n i) 4 1 := by
  classical
  ext y
  constructor
  · rintro ⟨⟨a,b⟩,_,rfl⟩
    let z (t : Fin 4) := b (![0,v,0,v] t,![0,0,w,w] t)
    refine ⟨vecMulVec a z,rank_vecMulVec_le _ _,?_⟩
    funext x
    by_cases hx : Box.valid (allowed i j k v w) x
    · simp only [putMatrix,point,ite_eq_left hx,vecMulVec_apply]
      congr 1
      rcases ((hx j).2.1 rfl).imp_right Fin.ext with r|r <;>
        rcases ((hx k).2.2 rfl).imp_right Fin.ext with q|q
      · rw [r,q]; rfl
      · rw [r,q]; by_cases e : w = 0 <;> simp [asColumn,z,e]
      · rw [r,q]; by_cases e : v = 0 <;> simp [asColumn,z,e]
      · rw [r,q]; by_cases e : v = 0 <;> by_cases f : w = 0 <;> simp [asColumn,z,e,f]
    simp [putMatrix,point,hx]
  · rintro ⟨X,hX,rfl⟩
    obtain ⟨A,B,rfl⟩ := (rank_iff_product X 1).mp hX
    refine ⟨(fun a => A a 0,fun z => B 0 (asColumn j k z)),⟨Set.mem_univ _,Set.mem_univ _⟩,?_⟩
    funext x
    simp [putMatrix,point,Matrix.mul_apply]

end IrreducibleTensorCenters.ProductCone
