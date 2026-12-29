module

public import IrreducibleTensorCenters.ExtremalCoordinates
public import IrreducibleTensorCenters.RigidReconstruct

/-! # A product family in the original ambient coordinates -/
@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset Two Function

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {i : ι} {x D : Arr n K}

/-- The large factor is full. A basis change on it is absorbed into u.
The columns of A and B need not be coordinate vectors. -/
structure ProductFrame (n : ι → ℕ) (K : Type) [Field K] where
  i : ι
  j : ι
  k : ι
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  big : 3 ≤ univ.sup n
  full : n i = univ.sup n
  A : Matrix (Fin (n j)) (Fin 2) K
  B : Matrix (Fin (n k)) (Fin 2) K
  ha : LinearIndependent K A.col
  hb : LinearIndependent K B.col
  v : ∀ r, Fin (n r) → K
  hv : ∀ r ∉ ({i,j,k} : Finset ι), v r ≠ 0

namespace ProductFrame
variable (C : ProductFrame n K)

def fixed (y : Word n) := ∏ r ∈ ({C.i,C.j,C.k} : Finset ι)ᶜ, C.v r (y r)

def point (u : Fin (n C.i) → K) (P : M K) : Arr n K := fun y =>
  u (y C.i) * C.fixed y * (C.A * P * C.B.transpose) (y C.j) (y C.k)

def contains (S : Set (Arr n K)) (D : Arr n K) : Prop :=
  ∀ x ∈ S, ∃ u P, x-D = C.point u P

def witness (S : Set (Arr n K)) (D : Arr n K) : Prop :=
  ∃ x ∈ S, ∃ u P, x-D = C.point u P ∧ u ≠ 0 ∧ P.det ≠ 0

end ProductFrame

def PlacedProduct (S : Set (Arr n K)) : Prop :=
  finrank K (diffSpan K S) = 4 * univ.sup n ∧
  ∃ C : ProductFrame n K, ∃ D, C.contains S D ∧ C.witness S D

theorem ProductShape.big_full (p : ProductShape S i) : n i = univ.sup n :=
  le_antisymm (le_sup (mem_univ _)) (p.2.1.ge.trans (legDim_le S i))

theorem ProductShape.standard (p : ProductShape S i)
    (b : Word n) : ∃ R : ProductReading S i,
    ∀ y : Word n, R.a (Fin.cast p.big_full (y i)) i = y i := by
  let a (t : Fin (univ.sup n)) := update b i (Fin.cast p.big_full.symm t)
  have e (y : Word n) : a (Fin.cast p.big_full (y i)) = splice {i} y b := by
    ext j
    by_cases h : j = i
    · subst j; simp [a,splice]
    · simp [a,h,splice]
  obtain ⟨g⟩ := p.2.2.grid
  have row : Samples (cutSupport S {i}) a := by
    intro x hx h
    funext y
    rw [← cutSupport_const hx y b,← e];exact h _
  exact ⟨⟨a,row,g⟩,fun y => by change a _ i = _;rw [e];simp [splice]⟩

theorem IsProductExtremal.placed (h : IsProductExtremal S) : PlacedProduct S := by
  obtain ⟨i,p,hh,D,hc,box,hn⟩ := h
  obtain ⟨q⟩ := Grid.pivot_exists (p.detection hh)
  obtain ⟨R,ha⟩ := p.standard q.b
  obtain ⟨F⟩ := Grid.frame_exists q R.g p.2.2
  have ij : i ≠ R.g.i := Ne.symm (by simpa using (mem_inter.mp R.g.hi).1)
  have ik : i ≠ F.j := Ne.symm (by simpa using F.other)
  let C : ProductFrame n K := ⟨i,R.g.i,F.j,ij,ik,F.diff,p.1,p.big_full,
    F.A,F.B,F.ha,F.hb,q.v,fun j _ => q.v_ne j⟩
  have fixed : ({i} : Finset ι)ᶜ \ active S = ({i,R.g.i,F.j} : Finset ι)ᶜ := by
    ext t
    by_cases e : t = i
    · simp [e]
    have m : t ∈ active S ↔ t = R.g.i ∨ t = F.j := by
      have a := Finset.ext_iff.mp F.eq t
      simpa [e] using a
    simp [e,m]
  have hw (x) (hx : x ∈ S) : x-D ∈ diffSpan K S := by rw [p.full hh.ge];exact box x hx
  have recov (x) (hx : x ∈ S) (u P) (e : R.read (x-D) = ProductReading.outer u P) :
      x-D = C.point (fun a => u (Fin.cast p.big_full a)) P := by
    funext y
    let a := Fin.cast p.big_full (y i)
    have split : R.g.read (slice ({i} : Finset ι)ᶜ y (x-D)) = u a • P := by
      have eq : slice ({i} : Finset ι)ᶜ y (x-D) = slice ({i} : Finset ι)ᶜ (R.a a) (x-D) := by
        funext z
        rw [slice_apply,slice_apply]
        apply congrArg (x-D)
        funext t
        by_cases ht : t = i
        · subst t; simp [splice,a,ha]
        · simp [splice,ht]
      rw [eq]
      ext s t
      rw [R.read_slice,e]; rfl
    have main := F.read _ (slice_support (hw x hx) _ y) y
    rw [slice_apply,splice_self,split,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul,fixed] at main
    rw [main]
    change _ = u a * q.fixed ({i,R.g.i,F.j} : Finset ι)ᶜ y *
      (F.A * P * F.B.transpose) (y R.g.i) (y F.j)
    ring
  refine ⟨hh,C,D,?_,?_⟩
  · intro x hx
    obtain ⟨u,P,e⟩ := (R.outer_iff (hw x hx)).mp (hc x hx)
    exact ⟨_,_,recov x hx u P e⟩
  · obtain ⟨x,hx,ns⟩ : ∃ x ∈ S, ¬IsSimple (x-D) := by
      by_contra! h
      exact hn h
    obtain ⟨u,P,e,hu,hp⟩ := (R.witness_iff p hh hc hx (hw x hx)).mp ns
    refine ⟨x,hx,_,P,recov x hx u P e,?_,hp⟩
    intro he
    apply hu
    funext t
    have ht := congrFun he (Fin.cast p.big_full.symm t)
    simpa using ht

end IrreducibleTensorCenters
