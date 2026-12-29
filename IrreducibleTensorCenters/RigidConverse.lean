module

public import IrreducibleTensorCenters.RigidCuts
public import IrreducibleTensorCenters.Fixed

/-! # The families of full affine dimension in the four-axis model -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Two Finset
open scoped Kronecker

variable {ι K : Type} [Field K]
namespace Two

theorem transformed_cross (P R : M K) (hp : P.det ≠ 0) (hr : R.det ≠ 0)
    {φ : M K ≃ₗ[K] M K} (hφ : Similitude φ) :
    (P ⊗ₖ (P.det⁻¹ • φ P) - R ⊗ₖ (R.det⁻¹ • φ R)).rank ≤ 2 := by
  obtain ⟨L,T,-,-,h⟩ := det_similitude_two hφ
  have bound (Q S : M K) (hQ : φ P = L * Q * T) (hS : φ R = L * S * T)
      (hd : (P ⊗ₖ (P.det⁻¹ • Q) - R ⊗ₖ (R.det⁻¹ • S)).rank ≤ 2) :
      (P ⊗ₖ (P.det⁻¹ • φ P) - R ⊗ₖ (R.det⁻¹ • φ R)).rank ≤ 2 := by
    have e : ((1 : M K) ⊗ₖ L) * (P ⊗ₖ (P.det⁻¹ • Q) - R ⊗ₖ (R.det⁻¹ • S)) *
        ((1 : M K) ⊗ₖ T) = P ⊗ₖ (P.det⁻¹ • φ P) - R ⊗ₖ (R.det⁻¹ • φ R) := by
      rw [Matrix.mul_sub,Matrix.sub_mul,← mul_kronecker_mul,← mul_kronecker_mul,
        ← mul_kronecker_mul,← mul_kronecker_mul,hQ,hS]
      simp
    rw [← e]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hd)
  exact h.elim (fun he => bound _ _ (he P) (he R) (det_example hp hr))
    (fun he => bound _ _ (he P) (he R) (det_example_transpose hp hr))

def trEquiv : M K ≃ₗ[K] M K where
  toFun := Matrix.transpose
  invFun := Matrix.transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose
  map_add' := transpose_add
  map_smul' := by intros; rfl

theorem Similitude.tr {φ : M K ≃ₗ[K] M K} (hφ : Similitude φ) :
    Similitude (φ.trans trEquiv) := by
  obtain ⟨c,hc,h⟩ := hφ
  exact ⟨c,hc,fun x => (det_transpose _).trans (h x)⟩

end Two
variable [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {x D : Arr n K}
variable {g : Grid S I} {h : Grid S Iᶜ} {φ : M K ≃ₗ[K] M K}

namespace Grid

theorem of_normalized {P : M K} (he : g.normalized h φ x = square P) :
    (∀ a b : Ix, g.sample h x a b = P a.1 a.2 * (P.det⁻¹ • φ.symm P) b.1 b.2) := by
  intro a b
  have ha : asMat (g.sample h x a) = P a.1 a.2 • (P.det⁻¹ • φ.symm P) := by
    apply φ.injective
    rw [map_smul,map_smul,φ.apply_symm_apply]
    ext i j
    have t : φ (asMat (g.sample h x a)) i j = P.det⁻¹ * (P a.1 a.2 * P i j) :=
      congrArg (fun Z : Matrix Ix Ix K => Z a (i,j)) he
    simp only [t,Matrix.smul_apply,smul_eq_mul]
    ring
  exact congrArg (fun X : M K => X b.1 b.2) ha

theorem four_condition (l : DoubleSide S I) (r : DoubleSide S Iᶜ) (hc : TensorCutCenter S I D)
    (hφ : Similitude φ) (hs : ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K) :
    ConditionB S := by
  intro x hx y hy
  obtain ⟨P,hp,ep⟩ := hs _ hx
  obtain ⟨R,hr,er⟩ := hs _ hy
  apply g.three_cuts h l r (sub_mem_diffSpan K hx hy)
  · rw [← sub_sub_sub_cancel_right x y D,flat_sub]
    have le := finrank_mono (mCols_sub_le (flat I (x-D)) (flat I (y-D)))
    have e := finrank_sup_add_finrank_inf_eq (mCols (flat I (x-D))) (mCols (flat I (y-D)))
    rw [finrank_mCols] at le
    rw [finrank_mCols,finrank_mCols] at e
    have := hc _ hx
    have := hc _ hy
    omega
  · have e {z : Arr n K} {Q} (eq : g.normalized h φ z = square Q) :
        g.cross h z = Q ⊗ₖ (Q.det⁻¹ • φ.symm Q) := by
      ext a b
      exact of_normalized eq (a.1,b.1) (a.2,b.2)
    rw [← sub_sub_sub_cancel_right x y D,map_sub,e ep.symm,e er.symm]
    exact transformed_cross P R hp hr (Similitude_inverse hφ)
  · have e {z : Arr n K} {Q} (eq : g.normalized h φ z = square Q) :
        g.other h z = Q ⊗ₖ (Q.det⁻¹ • (φ.symm.trans trEquiv) Q) := by
      ext a b
      exact of_normalized eq (a.1,b.1) (b.2,a.2)
    rw [← sub_sub_sub_cancel_right x y D,map_sub,e ep.symm,e er.symm]
    exact transformed_cross P R hp hr (Similitude_inverse hφ).tr

theorem four_nonsimple (hs : g.normalized h φ x ∈ squares K) : ¬ IsSimple x := by
  obtain ⟨P,hp,he⟩ := hs
  let Q := P.det⁻¹ • φ.symm P
  have hn : Q ≠ 0 := by
    intro e
    have eq : P = 0 := φ.symm.injective (by
      rw [map_zero]
      exact (smul_eq_zero.mp e).resolve_left (inv_ne_zero hp))
    exact hp (by simp [eq])
  obtain ⟨i,j,hij⟩ : ∃ i j, Q i j ≠ 0 := by
    by_contra! t
    exact hn (Matrix.ext t)
  let b := h.pick (i,j)
  have t : g.raw b x = Q i j • P := by
    ext a c
    exact (of_normalized he.symm (a,c) (i,j)).trans (mul_comm _ _)
  intro hx
  have ht : (g.raw b x).rank ≤ 1 := by
    refine (rank_submatrix_le _ _ _).trans ?_
    exact (slice_contraction I b _ _).trans (hx _)
  rw [t,rank_of_det_ne_zero (det_smul_ne hij hp),Fintype.card_fin] at ht
  omega


theorem four_directions [Infinite K] (hs : ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K)
    (hh : finrank K (diffSpan K S) = 9) :
    (diffSpan K S).map (g.normalized h φ) = LinearMap.range symPull := by
  rw [← squares_direction]
  apply eq_of_le_of_finrank_le
  · rw [map_le_iff_le_comap]
    apply span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [SetLike.mem_coe,mem_comap,← sub_sub_sub_cancel_right x y D,map_sub]
    exact sub_mem_diffSpan K (hs _ hx) (hs _ hy)
  rw [g.normalized_dim h φ,hh,squares_dim]

theorem four_detects [Infinite K] (hs : ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K)
    (hh : finrank K (diffSpan K S) = 9) : Detects S I := by
  have t : (1 : Matrix Ix Ix K) ∈ (diffSpan K S).map (g.normalized h φ) := by
    rw [four_directions hs hh,← squares_direction]
    exact square_identity _
  obtain ⟨x,hx,he⟩ := t
  refine ⟨x,hx,le_trans ?_ (g.normalized_rank_le h φ x)⟩
  rw [he,rank_one]
  decide

end Grid

omit [Fintype ι] [DecidableEq ι] in
theorem nonempty_of_nine (hh : finrank K (diffSpan K S) = 9) : S.Nonempty := by
  by_contra h
  have eq : diffSpan K S = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,_⟩
    exact (h ⟨x,hx⟩).elim
  rw [eq,finrank_bot] at hh
  omega

theorem IsFour.condition (hi4 : IsFour S) : ConditionB S := by
  obtain ⟨_,l,r,_,_,_,_,hc,hφ,hs⟩ := hi4
  exact Grid.four_condition l r hc hφ hs

/-- Full affine dimension rules out a center, also for reducible families. -/
theorem IsFour.no_center [Infinite K] (hi4 : IsFour S)
    (hh : finrank K (diffSpan K S) = 9) : ¬ ∃ T, IsCenter S T := by
  obtain ⟨I,_,_,_,_,D,_,hc,_,hs⟩ := hi4
  rintro ⟨T,hT⟩
  have eq : T = D := by
    apply flat_injective I
    apply matrixCenter_unique (Grid.four_detects hs hh).image
    · rintro _ ⟨x,hx,rfl⟩;exact hT _ hx I
    · rintro _ ⟨x,hx,rfl⟩;exact hc _ hx
  obtain ⟨x,hx⟩ := nonempty_of_nine hh
  subst T
  exact Grid.four_nonsimple (hs x hx) (hT x hx)

theorem four_converse [Infinite K] (hi : Irred id S) (hi4 : IsFour S)
    (hh : finrank K (diffSpan K S) = 9) : Candidate S :=
  ⟨hi,hi4.condition,hi4.no_center hh⟩

end IrreducibleTensorCenters
