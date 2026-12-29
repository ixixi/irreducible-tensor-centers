module

public import IrreducibleTensorCenters.FourGrid
public import IrreducibleTensorCenters.MatrixPlanes

/-! # Simultaneous polynomial conditions and affine spans -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset Two

variable {A σ K m p : Type} [Field K] {coord : A → σ → K} {T : Set A}
variable {P Q : A → Prop}

def Witness (coord : A → σ → K) (T : Set A) (P : A → Prop) : Prop :=
  ∃ f, PolyFn coord f ∧ (∃ x ∈ T, f x ≠ 0) ∧ (∀ x ∈ T, f x ≠ 0 → P x)

theorem Witness.exists (h : Witness coord T P) : ∃ x ∈ T, P x := by
  obtain ⟨f,_,⟨x,hx,hf⟩,t⟩ := h
  exact ⟨x,hx,t x hx hf⟩

theorem Witness.and (hi : Irred coord T) (hp : Witness coord T P) (hq : Witness coord T Q) :
    Witness coord T (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,he,ht⟩ := hp
  obtain ⟨g,hg,he',ht'⟩ := hq
  obtain ⟨x,hx,h₁,h₂⟩ := hi.meet hf hg he he'
  refine ⟨_,hf.mul hg,⟨x,hx,mul_ne_zero h₁ h₂⟩,?_⟩
  intro y hy h
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp h
  exact ⟨ht _ hy u,ht' _ hy v⟩

theorem PolyMat.witness [Fintype m] [Fintype p] {M : A → Matrix m p K}
    (h : PolyMat coord M) {k : ℕ} (hex : ∃ x ∈ T, k < (M x).rank) :
    Witness coord T (fun x => k < (M x).rank) := by
  simp only [← not_le, rank_le_iff_minors, not_forall] at hex
  obtain ⟨x,hx,i,j,hij⟩ := hex
  exact ⟨_, h.minor i j,⟨x,hx,hij⟩,fun y _ hy => lt_of_not_ge fun hh =>
    hy ((rank_le_iff_minors _ _).mp hh i j)⟩

theorem Irred.diffSpan_open [Fintype σ] {S : Set (σ → K)} (hi : Irred id S)
    {f : (σ → K) → K} (hf : PolyFn id f) (h0 : ∃ x ∈ S, f x ≠ 0) :
    diffSpan K {x | x ∈ S ∧ f x ≠ 0} = diffSpan K S := by
  let R := {x | x ∈ S ∧ f x ≠ 0}
  have hr : R ⊆ S := fun _ h => h.1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact sub_mem_diffSpan K (hr hx) (hr hy)
  obtain ⟨a,ha,hfa⟩ := h0
  rw [diffSpan_eq_span_sub K ha]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  change y-a ∈ diffSpan K R
  obtain ⟨D,hD⟩ := realize_mCols (diffSpan K R)
  let M (x : σ → K) : Matrix σ Unit K := Matrix.of fun i _ => x i - a i
  have hp : PolyMat id M := fun i _ => (PolyFn.var i).sub (.const _)
  by_contra h
  have hh : D.rank < (D.fromCols (M y)).rank := by
    by_contra! he
    have hg := (rank_fromCols_le_iff D (M y)).mp he
    rw [hD] at hg
    exact h (mCols_le.mp hg ())
  obtain ⟨z,hz,hfz,hgt⟩ := Witness.exists (Witness.and hi
    (show Witness id S (fun x => f x ≠ 0) from ⟨f,hf,⟨a,ha,hfa⟩,fun _ _ e => e⟩)
    ((hp.fromCols_const D).witness ⟨y,hy,hh⟩))
  apply (not_le_of_gt hgt)
  rw [rank_fromCols_le_iff,hD,mCols_le]
  exact fun _ => sub_mem_diffSpan K ⟨hz,hfz⟩ ⟨ha,hfa⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ι → ℕ}
variable {S : Set (Arr n K)} {I : Finset ι} {D x y : Arr n K}

theorem two_independent (hi : Irred id S) (hd : Detects S I) (hx : x-D ≠ 0) (hy : y-D ≠ 0) :
    ∃ z ∈ S,
      (1 < ((flat I (x-D)).fromCols (flat I (z-D))).rank ∧
       1 < ((flat Iᶜ (x-D)).fromCols (flat Iᶜ (z-D))).rank) ∧
      (1 < ((flat I (y-D)).fromCols (flat I (z-D))).rank ∧
       1 < ((flat Iᶜ (y-D)).fromCols (flat Iᶜ (z-D))).rank) := by
  have t {w : Arr n K} (hw : w-D ≠ 0) := Witness.and hi
    ((poly_flat_aug I D (w-D)).witness (exists_independent D
      ((by decide : (2:ℕ) ≤ 3).trans hd.support) hw))
    ((poly_flat_aug Iᶜ D (w-D)).witness (exists_independent D
      ((by decide : (2:ℕ) ≤ 3).trans hd.compl.support) hw))
  exact (Witness.and hi (t hx) (t hy)).exists

namespace Grid

def raw (g : Grid S I) (b : Word n) (x : Arr n K) : M K := g.read (slice I b x)

theorem raw_apply (g : Grid S I) (b : Word n) (x : Arr n K) (a : Ix) :
    g.raw b x a.1 a.2 = x (splice I (g.pick a) b) := rfl

theorem poly_raw (g : Grid S I) (b : Word n) (D : Arr n K) :
    PolyMat id (fun x => g.raw b (x-D)) :=
  fun i j => (PolyFn.var (splice I (g.pick (i,j)) b)).sub (.const _)

theorem det_raw (g : Grid S I) (b : Word n) (D : Arr n K) :
    PolyFn id (fun x => (g.raw b (x-D)).det) := by
  have t := g.poly_raw b D
  simp only [Matrix.det_fin_two]
  exact ((t 0 0).mul (t 1 1)).sub ((t 0 1).mul (t 1 0))

theorem slice_ne (g : Grid S I) {b : Word n} (h : (g.raw b x).det ≠ 0) :
    slice I b x ≠ 0 := by
  intro e
  have he : g.raw b x = 0 := by rw [raw,e]; rfl
  exact h (by rw [he,det_zero])

theorem raw_ne (g : Grid S I) {b : Word n} (h : (g.raw b x).det ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact g.slice_ne h (map_zero _)

theorem raw_not_scalar (hd : Detects S I) (hc : TensorCutCenter S I D)
    (g : Grid S I) {b : Word n} (hx : x ∈ S) (hy : y ∈ S)
    (h : (g.raw b (y-D)).det ≠ 0) (hind : 1 < ((flat I (x-D)).fromCols (flat I (y-D))).rank) :
    ¬ ∃ c : K, g.raw b (y-D) = c • g.raw b (x-D) := by
  rintro ⟨c,e⟩
  have mem (z) (hz : z ∈ S) : slice I b (z-D) ∈ cutSupport S I :=
    residual_le_support hd hc (Finset.Subset.refl _) hz (col_mem_mCols _ _)
  have eq : slice I b (y-D) = c • slice I b (x-D) := by
    apply sub_eq_zero.mp
    apply g.samples _ (Submodule.sub_mem _ (mem _ hy) (smul_mem _ c (mem _ hx)))
    rintro ⟨i,j⟩
    exact sub_eq_zero.mpr (congrArg (fun M : Two.M K => M i j) e)
  have le : mCols (flat I (y-D)) ≤ mCols (flat I (x-D)) := by
    have ey : K ∙ slice I b (y-D) = mCols (flat I (y-D)) :=
      eq_of_le_of_finrank_le (by rw [span_singleton_le_iff_mem]; exact col_mem_mCols _ _)
        (by rw [finrank_span_singleton (g.slice_ne h),finrank_mCols]; exact hc _ hy)
    rw [← ey,span_singleton_le_iff_mem,eq]
    exact smul_mem _ _ (col_mem_mCols _ _)
  rw [rank_fromCols,sup_eq_left.mpr le,finrank_mCols] at hind
  exact not_le_of_gt hind (hc _ hx)

end Grid
end IrreducibleTensorCenters
