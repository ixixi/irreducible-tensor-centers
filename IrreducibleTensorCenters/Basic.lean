module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Affine directions and polynomial tests -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

section Differences

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The direction space of the affine span. -/
def diffSpan (S : Set V) : Submodule K V :=
  Submodule.span K {z | ∃ x ∈ S, ∃ y ∈ S, x - y = z}

theorem sub_mem_diffSpan {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ diffSpan K S :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem diffSpan_eq_span_sub {S : Set V} {x₀ : V} (h₀ : x₀ ∈ S) :
    diffSpan K S = Submodule.span K ((fun x => x - x₀) '' S) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← sub_sub_sub_cancel_right x y x₀]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      (Submodule.subset_span ⟨y, hy, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact sub_mem_diffSpan K hx h₀

theorem diffSpan_image {U : Type*} [AddCommGroup U] [Module K U] (L : V →ₗ[K] U) (S : Set V) :
    diffSpan K (L '' S) = (diffSpan K S).map L := by
  unfold diffSpan
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub L x y⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨L x, ⟨x,hx,rfl⟩, L y, ⟨y,hy,rfl⟩, (map_sub L x y).symm⟩

end Differences

variable {A B σ τ K : Type} [Field K]

/-- Polynomial functions in the specified coordinates, with coefficients in the base field. -/
inductive PolyFn (coord : A → σ → K) : (A → K) → Prop
  | var (i : σ) : PolyFn coord (fun x => coord x i)
  | const (c : K) : PolyFn coord (fun _ => c)
  | add {f g : A → K} : PolyFn coord f → PolyFn coord g → PolyFn coord (fun x => f x + g x)
  | mul {f g : A → K} : PolyFn coord f → PolyFn coord g → PolyFn coord (fun x => f x * g x)

/-- Nonempty and any two nonempty principal relative opens meet. -/
structure Irred (coord : A → σ → K) (S : Set A) : Prop where
  nonempty : S.Nonempty
  meet : ∀ {f g : A → K}, PolyFn coord f → PolyFn coord g →
    (∃ x ∈ S, f x ≠ 0) → (∃ x ∈ S, g x ≠ 0) → ∃ x ∈ S, f x ≠ 0 ∧ g x ≠ 0

variable {coord : A → σ → K} {coord' : B → τ → K}

theorem PolyFn.sub {f g : A → K} (hf : PolyFn coord f) (hg : PolyFn coord g) :
    PolyFn coord (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((PolyFn.const (-1)).mul hg)

theorem PolyFn.sum {ι : Type*} (s : Finset ι) {f : ι → A → K}
    (hf : ∀ i ∈ s, PolyFn coord (f i)) :
    PolyFn coord (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PolyFn.const (coord := coord) (0 : K))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem PolyFn.prod {ι : Type*} (s : Finset ι) {f : ι → A → K}
    (hf : ∀ i ∈ s, PolyFn coord (f i)) :
    PolyFn coord (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PolyFn.const (coord := coord) (1 : K))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem PolyFn.comp {f : B → K} (hf : PolyFn coord' f) {F : A → B}
    (hF : ∀ i, PolyFn coord (fun x => coord' (F x) i)) :
    PolyFn coord (fun x => f (F x)) := by
  induction hf with
  | var i => exact hF i
  | const c => exact .const c
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Irred.image {S : Set A} (h : Irred coord S) {F : A → B}
    (hF : ∀ i, PolyFn coord (fun x => coord' (F x) i)) : Irred coord' (F '' S) := by
  refine ⟨h.nonempty.image F, ?_⟩
  rintro f g hf hg ⟨_, ⟨x,hx,rfl⟩, hfx⟩ ⟨_, ⟨y,hy,rfl⟩, hgy⟩
  obtain ⟨z,hz,a,b⟩ := h.meet (hf.comp hF) (hg.comp hF) ⟨x,hx,hfx⟩ ⟨y,hy,hgy⟩
  exact ⟨F z, ⟨z,hz,rfl⟩, a,b⟩

variable {m n : Type}

def matrixLeft (S : Set (Matrix m n K)) : Submodule K (m → K) :=
  Submodule.span K {v | ∃ Z ∈ diffSpan K S, ∃ j, Z.col j = v}

def matrixRight (S : Set (Matrix m n K)) : Submodule K (n → K) :=
  Submodule.span K {v | ∃ Z ∈ diffSpan K S, ∃ i, Z.row i = v}

def MatrixIrred (S : Set (Matrix m n K)) : Prop :=
  Irred (fun (X : Matrix m n K) (ij : m × n) => X ij.1 ij.2) S

end IrreducibleTensorCenters
