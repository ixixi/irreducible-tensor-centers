module

public import IrreducibleTensorCenters.ModelCone
public import IrreducibleTensorCenters.ModelRankOne

/-! # Principal open charts for computing dimensions of the models -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
variable {A σ τ K : Type} [Field K]

/-- The two maps must cover the indicated opens. They need not be mutual inverses. -/
structure DimChart (coord : A → σ → K) (S : Set A) (τ : Type) where
  source : (τ → K) → K
  target : A → K
  forward : (τ → K) → A
  back : A → τ → K
  source_poly : PolyFn id source
  target_poly : PolyFn coord target
  exists_source : ∃ t, source t ≠ 0
  forward_rat : ∀ i, ∃ f g, PolyFn id f ∧ PolyFn id g ∧
    ∀ t, source t ≠ 0 → g t ≠ 0 ∧ coord (forward t) i * g t = f t
  back_rat : ∀ i, ∃ f g, PolyFn coord f ∧ PolyFn coord g ∧
    ∀ x ∈ S, target x ≠ 0 → g x ≠ 0 ∧ back x i * g x = f x
  cover : ∀ x ∈ S, target x ≠ 0 → ∃ t, source t ≠ 0 ∧ forward t = x
  onto : ∀ t, source t ≠ 0 → ∃ x ∈ S, target x ≠ 0 ∧ back x = t

/-- A polynomial parametrization on the source, and a coordinate projection
covering the source open subset. -/
def DimChart.projection {coord : A → σ → K} {S : Set A} (a : τ) (b : σ)
    (F : (τ → K) → A) (p : τ → σ)
    (hf : ∀ i, PolyFn id (fun z => coord (F z) i)) (hb : ∀ t, coord (F t) b = t a)
    (cover : ∀ x ∈ S, coord x b ≠ 0 → ∃ t, F t = x)
    (onto : ∀ t : τ → K, t a ≠ 0 → ∃ x ∈ S, coord x b ≠ 0 ∧ ∀ i, coord x (p i) = t i) :
    DimChart coord S τ where
  source := fun t => t a
  target := fun x => coord x b
  forward := F
  back := fun x i => coord x (p i)
  source_poly := PolyFn.var a
  target_poly := PolyFn.var b
  exists_source := ⟨fun _ => 1,one_ne_zero⟩
  forward_rat := fun i => ⟨_,_,hf i,.const 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩
  back_rat := fun i => ⟨_,_,.var (p i),.const 1,fun _ _ _ => ⟨one_ne_zero,mul_one _⟩⟩
  cover := by
    intro x hx h
    obtain ⟨t,rfl⟩ := cover x hx h
    exact ⟨t,by rwa [← hb t],rfl⟩
  onto := by
    intro t ht
    obtain ⟨x,hx,bx,he⟩ := onto t ht
    exact ⟨x,hx,bx,funext he⟩

def Cone.dimChart {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (c : Word n) :
    DimChart id (Cone n K) (Index c) :=
  DimChart.projection none c (point c) (entry c) (poly c) (base c)
    (fun _ hx => represent c hx) (prescribe c)

def RankOne.dimChart {m n : ℕ} (r : Fin m) (s : Fin n) :
    DimChart matrixCoords (rankCone K m n 1) (Index r s) :=
  DimChart.projection none (r,s) (point r s) (entry r s) (poly r s) (base r s)
    (fun _ hx => represent r s hx) (prescribe r s)

end IrreducibleTensorCenters
