module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.KrullDimension.Basic
import IrreducibleTensorCenters.CenterFrame
import IrreducibleTensorCenters.Maximum
import IrreducibleTensorCenters.Dimension

/-! # Detecting a common center and comparing two dimensions

Suppose every difference in an irreducible tensor family has matrix rank at
most two on every cut. A linear combination of differences may still attain
rank at least three. With at least five active axes this happens precisely when
one translation makes every member simple. A fixed cut with enough variation on each side
allows detection using only three points.

Over an infinite field, four binary axes illustrate how different the two
extremal problems are. Among such families without a center, the largest
affine dimension is nine, while the largest closure dimension is eight. The
last three statements give the bounds in arbitrary formats and specify when
they are sharp.
-/
@[expose] public section
noncomputable section
namespace PalomarC3a

open scoped ENat
variable {ι K : Type} {n : ι → ℕ} [Field K]

/-- An entry of an array is indexed by one coordinate on each axis. -/
abbrev Index (n : ι → ℕ) := (i : ι) → Fin (n i)
/-- A tensor is an array of field elements, one for each index. -/
abbrev Tensor (n : ι → ℕ) (K : Type) := Index n → K

/-- Irreducibility in the Zariski topology on K-points. The set need not be closed. -/
def Irreducible (S : Set (Tensor n K)) : Prop :=
  S.Nonempty ∧ ∀ p q : MvPolynomial (Index n) K,
    (∃ x ∈ S, MvPolynomial.eval x p ≠ 0) →
    (∃ x ∈ S, MvPolynomial.eval x q ≠ 0) →
    ∃ x ∈ S, MvPolynomial.eval x p ≠ 0 ∧ MvPolynomial.eval x q ≠ 0

/-- The direction space of the affine hull. -/
def directions {V : Type} [AddCommGroup V] [Module K V] (S : Set V) : Submodule K V :=
  Submodule.span K {z | ∃ x ∈ S, ∃ y ∈ S, x - y = z}

/-- Krull dimension of the coordinate ring modulo all polynomials vanishing on S. -/
def closureDim (S : Set (Tensor n K)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Index n) K ⧸ (⨅ x ∈ S, RingHom.ker (MvPolynomial.eval x)))

variable [DecidableEq ι] [Fintype ι]

/-- Rows supply the coordinates in I and columns supply the other coordinates.
Using full indices on both sides repeats rows and columns without changing rank. -/
def flatten (I : Finset ι) (x : Tensor n K) : Matrix (Index n) (Index n) K :=
  Matrix.of (fun a b => x (fun i => if i ∈ I then a i else b i))

/-- Condition (B) tests individual pairwise differences across all cuts. -/
def ConditionB (S : Set (Tensor n K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ I, (flatten I (x - y)).rank ≤ 2

/-- Each translate x - D is simple, including zero. D need not be a member of S. -/
def Center (S : Set (Tensor n K)) (D : Tensor n K) : Prop :=
  ∀ x ∈ S, ∀ I, (flatten I (x - D)).rank ≤ 1

/-- Span of the columns in the direction space of the flattened family. -/
def support (S : Set (Tensor n K)) (I : Finset ι) : Submodule K (Tensor n K) :=
  Submodule.span K {v | ∃ Z ∈ directions (K := K) (flatten I '' S), ∃ j, Z.col j = v}

/-- Axes whose singleton flattenings have column support of dimension at least two. -/
def active (S : Set (Tensor n K)) : Finset ι :=
  Finset.univ.filter (fun i => 2 ≤ Module.finrank K (support S {i}))

/-- One side of the cut contains two active axes or has support dimension at least three. -/
def wide (S : Set (Tensor n K)) (I : Finset ι) : Prop :=
  2 ≤ (I ∩ active S).card ∨ 3 ≤ Module.finrank K (support S I)

/-- An irreducible family satisfying (B) with no common center. -/
def CenterlessFamily (S : Set (Tensor n K)) : Prop :=
  Irreducible S ∧ ConditionB S ∧ ¬ ∃ D, Center S D

/-- The proposed largest affine dimension among families without a center. -/
def affineBound (n : ι → ℕ) : ℕ :=
  max (max (1 + ∑ i, (n i - 1)) (4 * Finset.univ.sup n)) (if 4 ≤ Fintype.card ι then 9 else 0)

/-- The proposed largest dimension of the Zariski closure, with or without a center. -/
def closureBound (n : ι → ℕ) : ℕ :=
  max (1 + ∑ i, (n i - 1)) (max (2 * Finset.univ.sup n) 8)

variable {S : Set (Tensor n K)}

omit [DecidableEq ι] [Fintype ι] in
private theorem irred_iff :
    Irreducible S ↔ IrreducibleTensorCenters.Irred id S := by
  constructor
  · rintro ⟨hne,meet⟩
    refine ⟨hne,?_⟩
    intro f g hf hg
    obtain ⟨p,hp⟩ := hf.to_mv
    obtain ⟨q,hq⟩ := hg.to_mv
    change ∀ x, MvPolynomial.eval x p = f x at hp
    change ∀ x, MvPolynomial.eval x q = g x at hq
    simpa only [hp,hq] using meet p q
  · intro h
    exact ⟨h.nonempty,fun p q => h.meet (IrreducibleTensorCenters.poly_eval id p)
      (IrreducibleTensorCenters.poly_eval id q)⟩

private theorem family_iff :
    CenterlessFamily S ↔ IrreducibleTensorCenters.Candidate S := by
  unfold CenterlessFamily
  rw [irred_iff]
  rfl

/-- Theorems 1.1 and 5.2. Rank three or more in the direction space detects
a common center once five axes are active. Any such center is unique. -/
theorem center_criterion (hi : Irreducible S) (hb : ConditionB S) (he : 5 ≤ (active S).card) :
    ((∃ D, Center S D) ↔ ∃ I, ∃ w ∈ directions (K := K) S, 3 ≤ (flatten I w).rank) ∧
    ((∃ D, Center S D) → ∃! D, Center S D) := by
  have h := IrreducibleTensorCenters.center_iff_highRank (irred_iff.mp hi) hb he
  exact ⟨h,fun hc => IrreducibleTensorCenters.common_center (irred_iff.mp hi) hb (h.mp hc) he⟩

/-- Theorem 5.2. For each eligible cut and scalar, a single triple suffices. -/
theorem three_point_test (hi : Irreducible S) (hb : ConditionB S) (he : 5 ≤ (active S).card)
    (I : Finset ι) (hl : wide S I) (hr : wide S Iᶜ) (a : K) (ha : a ≠ 0) (ha' : a ≠ 1) :
    (∃ D, Center S D) ↔
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, 3 ≤ (flatten I ((x - y) - a • (z - y))).rank := by
  exact IrreducibleTensorCenters.center_iff_three_point (irred_iff.mp hi) hb he hl hr ha ha'

/-- The upper bound accompanying Theorem 1.2 holds over every field. -/
theorem affine_upper (hn : ∀ i, 2 ≤ n i) (h : CenterlessFamily S) :
    Module.finrank K (directions (K := K) S) ≤ affineBound n := by
  exact IrreducibleTensorCenters.affine_upper hn (family_iff.mp h)

/-- Theorem 1.2. The largest affine dimension without a center is attained. -/
theorem affine_maximum (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    IsGreatest {k : ℕ | ∃ S : Set (Tensor n K), CenterlessFamily S ∧
      Module.finrank K (directions (K := K) S) = k} (affineBound n) := by
  simp only [family_iff]
  exact IrreducibleTensorCenters.affine_maximum K hd hn

/-- Theorem 1.3. The largest closure dimension is attained even without a center. -/
theorem closure_maxima (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    IsGreatest {r | ∃ S : Set (Tensor n K), CenterlessFamily S ∧ closureDim S = r}
      (closureBound n : ℕ) ∧
    IsGreatest {r | ∃ S : Set (Tensor n K), Irreducible S ∧ ConditionB S ∧ closureDim S = r}
      (closureBound n : ℕ) := by
  simp only [family_iff, irred_iff]
  exact IrreducibleTensorCenters.dimension_maxima K hd hn

end PalomarC3a
