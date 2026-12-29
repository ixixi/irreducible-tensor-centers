module

public import IrreducibleTensorCenters.Basic

/-! # Coordinate tensors, cut maps and centers

We repeat rows and columns: fixing an entry on the opposite side makes no
difference to the corresponding row or column. This lets every cut act on
a common coordinate space.
-/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

variable {ι K : Type} {n : ι → ℕ}

abbrev Word (n : ι → ℕ) := (i : ι) → Fin (n i)
abbrev Arr (n : ι → ℕ) (K : Type) := Word n → K

variable [DecidableEq ι]

def splice (I : Finset ι) (a b : Word n) : Word n :=
  fun i => if i ∈ I then a i else b i

def flat (I : Finset ι) (x : Arr n K) : Matrix (Word n) (Word n) K :=
  Matrix.of (fun a b => x (splice I a b))

@[simp] theorem flat_apply (I : Finset ι) (x : Arr n K) (a b : Word n) :
    flat I x a b = x (splice I a b) := rfl

@[simp] theorem splice_self (I : Finset ι) (a : Word n) : splice I a a = a := by
  funext i
  simp [splice]

theorem flat_injective (I : Finset ι) : Function.Injective (flat I : Arr n K → _) := by
  intro x y e
  funext a
  simpa using congrArg (fun M : Matrix (Word n) (Word n) K => M a a) e

variable [Field K]

def flatMap (I : Finset ι) : Arr n K →ₗ[K] Matrix (Word n) (Word n) K where
  toFun := flat I
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flat_sub (I : Finset ι) (x y : Arr n K) :
    flat I (x-y) = flat I x - flat I y := rfl

variable [Fintype ι]

def IsSimple (x : Arr n K) : Prop := ∀ I, (flat I x).rank ≤ 1

def IsCenter (S : Set (Arr n K)) (D : Arr n K) : Prop := ∀ x ∈ S, IsSimple (x - D)

def ConditionB (S : Set (Arr n K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ I, (flat I (x - y)).rank ≤ 2

def LowRank (W : Submodule K (Arr n K)) : Prop := ∀ z ∈ W, ∀ I, (flat I z).rank ≤ 2

def HighRank (S : Set (Arr n K)) : Prop := ∃ I, ∃ z ∈ diffSpan K S, 3 ≤ (flat I z).rank

def cutSupport (S : Set (Arr n K)) (I : Finset ι) : Submodule K (Arr n K) :=
  matrixLeft (flat I '' S)

def legDim (S : Set (Arr n K)) (i : ι) : ℕ := Module.finrank K (cutSupport S {i})

def active (S : Set (Arr n K)) : Finset ι := Finset.univ.filter (fun i => 2 ≤ legDim S i)

def affineCap (n : ι → ℕ) : ℕ :=
  max (max (1 + ∑ i, (n i - 1)) (4 * Finset.univ.sup n)) (if 4 ≤ Fintype.card ι then 9 else 0)

omit [Fintype ι] in
theorem matrixIrred_flat {S : Set (Arr n K)} (h : Irred id S) (I : Finset ι) :
    MatrixIrred (flat I '' S) := by
  exact h.image (coord' := fun (X : Matrix (Word n) (Word n) K) (ij : Word n × Word n) => X ij.1 ij.2)
    (F := flat I) (fun ij => .var (splice I ij.1 ij.2))

theorem ConditionB.flat_image {S : Set (Arr n K)} (h : ConditionB S) (I : Finset ι) :
    ∀ X ∈ flat I '' S, ∀ Y ∈ flat I '' S, (X - Y).rank ≤ 2 := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact h x hx y hy I

omit [Fintype ι] in
theorem diffSpan_flat (I : Finset ι) (S : Set (Arr n K)) :
    diffSpan K (flat I '' S) = (diffSpan K S).map (flatMap I) :=
  diffSpan_image K (flatMap I) S

end IrreducibleTensorCenters
