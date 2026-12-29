module

public import IrreducibleTensorCenters.RigidModel

/-! # Four active axes at or above affine dimension eight -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset Two
open scoped Kronecker
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {D : Arr n K}

namespace Grid

variable (g : Grid S I) (h : Grid S Iᶜ)

def readMap : Arr n K →ₗ[K] M K where
  toFun := g.read
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem full_projection (hc : TensorCutCenter S I D)
    (h4 : finrank K (cutSupport S I) = 4)
    {R : Set (Arr n K)} (hr : R ⊆ S) (he : diffSpan K R = diffSpan K S)
    (b : Word n) (hp : ∀ x : R, (g.raw b (x.val-D)).det ≠ 0) :
    span K (Set.range (fun x : R => g.raw b (x.val-D))) = ⊤ := by
  let C := cutSupport S I
  let L := g.readMap.domRestrict C
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply g.samples _ x.property
    rintro ⟨i,j⟩
    exact congrArg (fun T : M K => T i j) hx
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h4.trans dim_two.symm)).mp hL
  let U := span K (Set.range (fun x : R => g.raw b (x.val-D)))
  have m (x : R) (a : Word n) : g.readMap (slice I a (x.val-D)) ∈ U := by
    have eq : K ∙ slice I b (x.val-D) = mCols (flat I (x.val-D)) :=
      eq_of_le_of_finrank_le (by rw [span_singleton_le_iff_mem];exact col_mem_mCols _ _)
        (by rw [finrank_span_singleton (g.slice_ne (hp x)),finrank_mCols];exact hc _ (hr x.property))
    have t : slice I a (x.val-D) ∈ mCols (flat I (x.val-D)) := col_mem_mCols _ _
    rw [← eq,mem_span_singleton] at t
    obtain ⟨c,ht⟩ := t
    rw [← ht,map_smul]
    exact U.smul_mem _ (subset_span ⟨x,rfl⟩)
  have le : C ≤ U.comap g.readMap := by
    apply cutSupport_le.mpr
    rw [← he]
    intro z hz a
    induction hz using span_induction with
    | mem z hz =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hz
      rw [mem_comap,← sub_sub_sub_cancel_right x y D,map_sub,map_sub]
      exact U.sub_mem (m ⟨x,hx⟩ a) (m ⟨y,hy⟩ a)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ h₁ h₂ => rw [map_add];exact add_mem h₁ h₂
    | smul c x _ h₁ => rw [map_smul];exact smul_mem _ c h₁
  apply top_unique
  intro p _
  obtain ⟨u,rfl⟩ := hsur p
  exact le u.property

theorem extend_squares (hc : TensorCutCenter S I D) (φ : M K ≃ₗ[K] M K)
    {R : Set (Arr n K)} (hr : R.Nonempty) (hi : R ⊆ S) (he : diffSpan K R = diffSpan K S)
    (hR : ∀ x ∈ R, g.normalized h φ (x-D) ∈ squares K) :
    ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K := by
  obtain ⟨z,hz⟩ := hr
  let L := g.normalized h φ
  have m (u : Arr n K) (hu : u ∈ diffSpan K R) : L u ∈ diffSpan K (squares K) := by
    induction hu using span_induction with
    | mem u hu =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hu
      rw [← sub_sub_sub_cancel_right x y D,map_sub]
      exact sub_mem_diffSpan K (hR _ hx) (hR _ hy)
    | zero => rw [map_zero];exact zero_mem _
    | add x y _ _ h₁ h₂ => rw [map_add];exact add_mem h₁ h₂
    | smul c x _ h₁ => rw [map_smul];exact smul_mem _ c h₁
  intro x hx
  apply square_of_direction _ _ (hR _ hz)
  · rw [← map_sub,sub_sub_sub_cancel_right]
    exact m _ (by rw [he];exact sub_mem_diffSpan K hx (hi hz))
  · intro a b c d
    have hrk := (g.normalized_rank_le h φ (x-D)).trans (hc _ hx)
    have t := (rank_le_iff_minors _ 1).mp hrk ![a,c] ![b,d]
    change ((g.normalized h φ (x-D)).submatrix (![a,c] : Fin 2 → Ix) (![b,d] : Fin 2 → Ix)).det = 0 at t
    rw [Matrix.det_fin_two,sub_eq_zero] at t
    exact t

theorem normalize_point (φ : M K ≃ₗ[K] M K) (x : Arr n K) (P Q : M K)
    (he : g.cross h x = P ⊗ₖ Q) (hp : P.det ≠ 0)
    (e : φ P = P.det • Q) : g.normalized h φ.symm x = square P := by
  have inv : φ.symm Q = P.det⁻¹ • P := by
    apply φ.injective
    rw [φ.apply_symm_apply,map_smul,e,inv_smul_smul₀ hp]
  ext a b
  have ha : asMat (g.sample h x a) = P a.1 a.2 • Q := by
    ext i j
    exact congrArg (fun Y : Matrix Ix Ix K => Y (a.1,i) (a.2,j)) he
  change φ.symm (asMat (g.sample h x a)) b.1 b.2 = _
  rw [ha,map_smul,inv]
  simp only [square,of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end Grid

theorem Similitude_inverse {φ : M K ≃ₗ[K] M K} (h : Similitude φ) : Similitude φ.symm := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c⁻¹,inv_ne_zero hc,fun P => ?_⟩
  have he := h (φ.symm P)
  rw [φ.apply_symm_apply] at he
  rw [he,inv_mul_cancel_left₀ hc]


theorem four_rigid_detecting (hc : Candidate S) (hd : HighRank S) (ha : (active S).card = 4)
    (hh : 8 ≤ finrank K (diffSpan K S)) :
    ∃ I, Detects S I ∧ DoubleSide S I ∧ DoubleSide S Iᶜ ∧
      ∃ (g : Grid S I) (h : Grid S Iᶜ) (D : Arr n K) (φ : M K ≃ₗ[K] M K),
        TensorCutCenter S I D ∧ Similitude φ ∧
          ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K := by
  obtain ⟨I,D,hI,hD,h4⟩ := full_side_center hc hd ha hh
  obtain ⟨hl,hr⟩ := four_sides hc ha hI
  obtain ⟨g⟩ := hl.grid
  obtain ⟨h⟩ := hr.grid
  refine ⟨I,hI,hl,hr,g,h,D,?_⟩
  obtain ⟨hi,hb,hn'⟩ := hc
  have hn : ¬ IsCenter S D := fun he => hn' ⟨D,he⟩
  have hd := hI
  have hc := hD
  obtain ⟨b,xb,hxb,hb'⟩ := g.witness hi hb hd hc hn
  obtain ⟨a,xa,hxa,ha'⟩ := h.witness hi hb hd.compl hc.compl hn
  let f := fun x => (g.raw b (x-D)).det * (h.raw a (x-D)).det
  have hf : PolyFn id f := (g.det_raw b D).mul (h.det_raw a D)
  have h0 : ∃ x ∈ S, f x ≠ 0 := by
    obtain ⟨x,hx,hg,hh⟩ := hi.meet (g.det_raw b D) (h.det_raw a D)
      ⟨xb,hxb,hb'⟩ ⟨xa,hxa,ha'⟩
    exact ⟨x,hx,mul_ne_zero hg hh⟩
  let R := {x | x ∈ S ∧ f x ≠ 0}
  have hi' : Irred id R := hi.open_ne hf h0
  have he : diffSpan K R = diffSpan K S := hi.diffSpan_open hf h0
  have hd' : Detects R I := by unfold Detects;rw [he];exact hd
  let P (x : R) := g.raw b (x.val-D)
  let T (x : R) := h.raw a (x.val-D)
  let t (x : R) := (Grid.pivot I a b (x.val-D))⁻¹
  let Q (x : R) := t x • T x
  have hp (x : R) : (P x).det ≠ 0 := (mul_ne_zero_iff.mp x.property.2).1
  have ht (x : R) : (T x).det ≠ 0 := (mul_ne_zero_iff.mp x.property.2).2
  have hz (x : R) : Grid.pivot I a b (x.val-D) ≠ 0 :=
    g.pivot_ne h (hc _ x.property.1) (hp x) (ht x)
  have ht' (x : R) : t x ≠ 0 := inv_ne_zero (hz x)
  have hq (x : R) : (Q x).det ≠ 0 := det_smul_ne (ht' x) (ht x)
  have fac (x : R) : g.cross h (x.val - D) = (P x) ⊗ₖ (Q x) :=
    g.factor h (hc _ x.property.1) (hz x)
  have cross (x y : R) : (P x ⊗ₖ Q x - P y ⊗ₖ Q y).rank ≤ 2 := by
    rw [← fac,← fac]
    exact g.cross_bounded h hb D x.property.1 y.property.1
  have compare (x z : R)
      (e : 1 < ((flat I (x.val-D)).fromCols (flat I (z.val-D))).rank ∧
           1 < ((flat Iᶜ (x.val-D)).fromCols (flat Iᶜ (z.val-D))).rank) :
      (P x).det * (Q x).det = (P z).det * (Q z).det :=
    (det_relation (hp x) (hq x) (hp z) (hq z)
      (g.raw_not_scalar hd hc x.property.1 z.property.1 (hp z) e.1)
      (not_scalar_scale (ht' z)
        (h.raw_not_scalar hd.compl hc.compl x.property.1 z.property.1 (ht z) e.2))
      (cross x z)).1
  have same (x y : R) : (P x).det * (Q x).det = (P y).det * (Q y).det := by
    obtain ⟨z,hz',hx,hy⟩ := two_independent hi' hd'
      (g.raw_ne (hp x)) (g.raw_ne (hp y))
    exact (compare x ⟨z,hz'⟩ hx).trans (compare y ⟨z,hz'⟩ hy).symm
  let w : R := hi'.nonempty.to_subtype.some

  have sur : span K (Set.range P) = ⊤ := g.full_projection hc h4 (fun _ hx => hx.1) he b hp
  obtain ⟨φ,hφ,eφ⟩ := scaled_graph P Q (mul_ne_zero (hp w) (hq w)) sur (fun x => same x w)
    (fun x y => by
      rw [← same x w]
      exact det_product_polar (hp x) (hq x) (hp y) (hq y) (same x y) (cross x y))
  refine ⟨φ.symm,hc,Similitude_inverse hφ,?_⟩
  apply g.extend_squares h hc _ hi'.nonempty (fun _ hx => hx.1) he
  intro x hx
  let z : R := ⟨x,hx⟩
  exact ⟨P z,hp z,(g.normalize_point h φ (x-D) _ _ (fac z) (hp z) (eφ z)).symm⟩

theorem four_rigid (hc : Candidate S) (hd : HighRank S) (ha : (active S).card = 4)
    (hh : 8 ≤ finrank K (diffSpan K S)) : IsFour S := by
  obtain ⟨I,_,h⟩ := four_rigid_detecting hc hd ha hh
  exact ⟨I,h⟩

end IrreducibleTensorCenters
