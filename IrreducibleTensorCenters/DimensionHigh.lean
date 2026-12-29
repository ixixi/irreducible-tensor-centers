module

public import IrreducibleTensorCenters.DimensionSingular
public import IrreducibleTensorCenters.ModelDimension
public import IrreducibleTensorCenters.ModelSingular
public import IrreducibleTensorCenters.Exception
public import IrreducibleTensorCenters.FourGrid
public import IrreducibleTensorCenters.LowSharp

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Matrix Submodule Finset
open scoped ENat

theorem singular_dim (K : Type) [Field K] [Infinite K] :
    familyDim matrixCoords (rankCone K 3 3 2) = 8 :=
  le_antisymm (Singular.dim_upper K) (singular_dim_lower K)

theorem Irred.dim_linear_diff {σ τ K : Type} [Field K] [Fintype σ] [Fintype τ]
    {S : Set (σ → K)} (hi : Irred id S) (f : (σ → K) →ₗ[K] (τ → K))
    (h : ∀ x ∈ diffSpan K S, f x = 0 → x = 0) : familyDim id (f '' S) = familyDim id S := by
  obtain ⟨a,ha⟩ := hi.nonempty
  have hp : ∀ i, PolyFn id (fun x => f x i) := PolyFn.linear_coord f
  have he : f '' ((fun x => x-a) '' S) = (fun y => y-f a) '' (f '' S) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun _ _ => map_sub f _ _
  have hu := (hi.translate a).dim_linear f (diffSpan K S)
    (by rintro _ ⟨x,hx,rfl⟩; exact sub_mem_diffSpan K hx ha) h
  rw [he, (hi.image (coord' := id) (F := f) hp).dim_sub,hi.dim_sub] at hu
  exact hu

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {S : Set (Arr n K)} {I : Finset ι}

def sampleCut {m p : ℕ} (I : Finset ι) (a : Fin m → Word n) (b : Fin p → Word n)
    (x : Arr n K) := (flat I x).submatrix a b

/-- Sample only coordinates on the two supports. The map is injective on
directions, even if the translation is not a point of the affine span. -/
theorem dim_sampleCut (hi : Irred id S) (D : Arr n K) {m p : ℕ}
    {a : Fin m → Word n} {b : Fin p → Word n}
    (ha : Samples (cutSupport S I) a) (hb : Samples (cutSupport S Iᶜ) b) :
    familyDim id S ≤ familyDim matrixCoords
      (sampleCut I a b '' ((fun x => x-D) '' S)) := by
  let T := (fun x => x-D) '' S
  let F : Arr n K →ₗ[K] (Fin m × Fin p → K) :=
    { toFun := fun x => matrixCoords (sampleCut I a b x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hker (x) (hx : x ∈ diffSpan K T) (hz : F x = 0) : x = 0 := by
    rw [show diffSpan K T = diffSpan K S from diffSpan_translate _ _] at hx
    have zero : sampleCut I a b x = 0 := by ext i j; exact congrFun hz (i,j)
    have hs := rank_sample ha hb (M := flat I x)
      (mCols_le.mpr fun t => slice_support hx _ _) (by
        rw [← flat_compl]; exact mCols_le.mpr fun t => slice_support hx _ _)
    by_contra hn
    have ht := rank_pos_flat I hn
    unfold sampleCut at zero
    rw [← hs,zero,rank_zero] at ht
    omega
  have hpoly : ∀ i, PolyFn id (fun x => matrixCoords (sampleCut I a b (x : Arr n K)) i) :=
    fun i => .var (splice I (a i.1) (b i.2))
  have hdim := ((hi.translate D).image (F := sampleCut I a b) (coord' := matrixCoords)
    hpoly).dim_poly_le (coord' := id) matrixCoords (fun i => PolyFn.var i)
  rw [Set.image_image] at hdim
  change familyDim id (F '' T) ≤ _ at hdim
  rwa [(hi.translate D).dim_linear_diff F hker,hi.dim_sub] at hdim

variable [Infinite K] {D : Arr n K}

theorem dim_no_cut (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hn : ¬ ∃ D, TensorCutCenter S I D) : familyDim id S ≤ 7 := by
  obtain ⟨x,hx⟩ := hi.nonempty
  have ha : ∃ a : Fin 3 → Word n, Samples (cutSupport S I) a := by
    rw [← (no_cut_case hi hb hd hn).1]; exact separating_rows _
  have hr : ∃ b : Fin 3 → Word n, Samples (cutSupport S Iᶜ) b := by
    rw [← (no_cut_case hi hb hd.compl (no_cut_compl hn)).1]; exact separating_rows _
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hr⟩ := hr
  apply (dim_sampleCut hi x ha hr).trans
  apply Singular.dim_family
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (rank_submatrix_le _ a b).trans (hb y hy x hx I)
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have he : sampleCut I a b (y-x) - sampleCut I a b (z-x) = sampleCut I a b (y-z) := by
      ext i j
      exact sub_sub_sub_cancel_right _ _ _
    rw [he]
    exact (rank_submatrix_le _ a b).trans (hb y hy z hz I)

theorem dim_cut (hi : Irred id S) (hd : Detects S I) (hc : TensorCutCenter S I D) :
    familyDim id S ≤
      ((finrank K (cutSupport S I) + finrank K (cutSupport S Iᶜ) - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨a,ha⟩ := separating_rows (cutSupport S I)
  obtain ⟨b,hr⟩ := separating_rows (cutSupport S Iᶜ)
  apply (dim_sampleCut hi D ha hr).trans
  have hl := hd.support
  have hr' := hd.compl.support
  rw [← rankCone_one_dim K (by omega) (by omega)]
  apply familyDim_mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact (rank_submatrix_le _ a b).trans (hc x hx)

theorem dim_high (hi : Irred id S) (hb : ConditionB S) (hd : HighRank S)
    (hn : ¬ ∃ D, IsCenter S D) : familyDim id S < (max (2 * univ.sup n) 8 : ℕ) := by
  obtain ⟨I,hI⟩ := hd
  change Detects S I at hI
  by_cases he : ∃ D, TensorCutCenter S I D
  · obtain ⟨D,hD⟩ := he
    apply lt_of_le_of_lt (dim_cut hi hI hD)
    have h := with_cut_case hi hb hI hD (fun e => hn ⟨D,e⟩)
    exact_mod_cast (show finrank K (cutSupport S I) + finrank K (cutSupport S Iᶜ) - 1 <
        max (2 * univ.sup n) 8 by
      rcases h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> have := l.dim <;> have := r.dim <;> omega)
  apply lt_of_le_of_lt (dim_no_cut hi hb hI he)
  exact_mod_cast (show 7 < max (2 * univ.sup n) 8 by omega)

end IrreducibleTensorCenters
