module

public import IrreducibleTensorCenters.DimensionBasic
public import IrreducibleTensorCenters.Closure
public import IrreducibleTensorCenters.LowSpace

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Finset
open scoped ENat
variable {σ τ K : Type} [Field K] {S T : Set (σ → K)}

theorem familyDim_closure (S : Set (σ → K)) : familyDim id (zClosure S) = familyDim id S := by
  have e : pointIdeal id (zClosure S) = pointIdeal id S := by
    refine le_antisymm (pointIdeal_anti _ (subset_zClosure S)) ?_
    intro p hp
    exact (mem_pointIdeal _).mpr fun _ hx => hx _ (poly_eval _ p) ((mem_pointIdeal _).mp hp)
  unfold familyDim
  rw [e]

theorem Irred.dim_dense (hi : Irred id T) (h : S ⊆ T) {d : ℕ}
    (hd : familyDim id T = d) (he : d ≤ familyDim id S) :
    T ⊆ zClosure S := by
  intro x hx f hf hz
  by_contra hn
  have hle := (add_le_add_left he 1).trans (hi.dim_drop h hf hz ⟨x,hx,hn⟩)
  rw [hd,← Nat.cast_succ] at hle
  exact Nat.not_succ_le_self d (by exact_mod_cast hle)

theorem Irred.dim_sub [Finite σ] (hi : Irred id S) (a : σ → K) :
    familyDim id ((fun x => x-a) '' S) = familyDim id S := by
  refine le_antisymm (hi.dim_poly_le _ fun i => (PolyFn.var i).sub (.const (a i))) ?_
  have h := (hi.translate a).dim_poly_le (coord' := id) (fun x => x+a)
    (fun i => (PolyFn.var i).add (.const (a i)))
  apply le_trans _ h
  exact familyDim_mono id fun x hx => ⟨_,⟨x,hx,rfl⟩,sub_add_cancel _ _⟩

theorem PolyFn.linear_coord [Fintype σ] (f : (σ → K) →ₗ[K] (τ → K)) (i : τ) :
    PolyFn id (fun x => f x i) := by
  let b := Pi.basisFun K σ
  have e : (fun x => f x i) = fun x => ∑ j, x j * f (b j) i := by
    funext x
    have h := congrFun (congrArg f (b.sum_repr x)) i
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b,Pi.basisFun_repr] using h.symm
  rw [e]
  exact PolyFn.sum _ fun j _ => (PolyFn.var j).mul (.const _)

theorem Irred.dim_linear [Fintype σ] [Fintype τ] (hi : Irred id S)
    (f : (σ → K) →ₗ[K] (τ → K)) (W : Submodule K (σ → K)) (hs : S ⊆ W)
    (h : ∀ x ∈ W, f x = 0 → x = 0) :
    familyDim id (f '' S) = familyDim id S := by
  have hp : ∀ i, PolyFn id (fun x => f x i) := PolyFn.linear_coord f
  refine le_antisymm (hi.dim_poly_le _ hp) ?_
  let F := f.comp W.subtype
  have hker : F.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x he
    exact Subtype.ext (h _ x.property he)
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective hker
  let G := W.subtype.comp g
  have hh := (hi.image (coord' := id) (F := f) hp).dim_poly_le (coord' := id) G
    (PolyFn.linear_coord G)
  apply le_trans _ hh
  apply familyDim_mono
  intro x hx
  refine ⟨_,⟨x,hx,rfl⟩,?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hg (⟨x,hs hx⟩ : W))

theorem familyDim_submodule [Fintype σ] [Infinite K] (W : Submodule K (σ → K)) :
    familyDim id (↑W : Set (σ → K)) = finrank K W := by
  let b := (finBasis K W).equivFun
  let F := W.subtype.comp b.symm.toLinearMap
  have e : F '' Set.univ = (↑W : Set (σ → K)) := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact (b.symm y).property
    · intro hx
      exact ⟨_,Set.mem_univ _,congrArg Subtype.val (b.symm_apply_apply (⟨x,hx⟩ : W))⟩
  have hf := (Irred.univ K _).dim_linear F ⊤ (fun _ _ => Submodule.mem_top) (by
    intro x _ hx
    apply b.symm.injective
    rw [map_zero]
    exact Subtype.ext hx)
  rwa [e,familyDim_univ,Fintype.card_fin] at hf

theorem familyDim_affine [Fintype σ] [Infinite K] (S : Set (σ → K)) (a : σ → K) :
    familyDim id {x | x-a ∈ diffSpan K S} = finrank K (diffSpan K S) := by
  let W := diffSpan K S
  have e : (fun x => x - (-a)) '' (↑W : Set (σ → K)) = {x | x-a ∈ diffSpan K S} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [W] using hy
    · intro hx
      exact ⟨x-a,hx,by simp⟩
  rw [← e, (irred_submodule W).dim_sub, familyDim_submodule]

theorem dim_affine_le [Fintype σ] [Infinite K] (hne : S.Nonempty) :
    familyDim id S ≤ finrank K (diffSpan K S) := by
  obtain ⟨a,ha⟩ := hne
  rw [← familyDim_affine S a]
  exact familyDim_mono id fun _ hx => sub_mem_diffSpan K hx ha

theorem dim_affine_eq [Fintype σ] [Infinite K] {a : σ → K} (ha : a ∈ S)
    (he : (finrank K (diffSpan K S) : WithBot ℕ∞) ≤ familyDim id S) :
    zClosure S = {x | x-a ∈ diffSpan K S} := by
  have hi : Irred id {x | x-a ∈ diffSpan K S} := by
    have hi := (irred_submodule (diffSpan K S)).translate (-a)
    rw [show (fun x => x - (-a)) '' (↑(diffSpan K S) : Set (σ → K)) =
      {x | x-a ∈ diffSpan K S} from by
        ext x; constructor
        · rintro ⟨y,hy,rfl⟩; simpa using hy
        · intro hx; exact ⟨x-a,hx,by simp⟩] at hi
    exact hi
  refine Set.Subset.antisymm ?_ (hi.dim_dense (fun _ hx => sub_mem_diffSpan K hx ha)
    (familyDim_affine S a) he)
  intro x hx
  rw [Set.mem_ofPred_eq,← closure_span S ⟨a,ha⟩]
  exact sub_mem_diffSpan K hx (subset_zClosure S ha)

end IrreducibleTensorCenters
