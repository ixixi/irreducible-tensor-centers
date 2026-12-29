module

public import IrreducibleTensorCenters.RigidInsert

/-! # Reconstruction of the four-factor model in the given ambient coordinates -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Two Finset FourChart
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}
variable {g : Grid S I} {h : Grid S Iᶜ} {p : Grid.Pivot S} {D x : Arr n K}
variable {φ : M K ≃ₗ[K] M K}

namespace Grid

theorem Frame.other (F : Frame p g) : F.j ∈ I :=
  (mem_inter.mp (show F.j ∈ I ∩ active S by rw [F.eq];simp)).1

theorem Frame.four (F : Frame p g) (G : Frame p h) :
    active S = {g.i,F.j,h.i,G.j} := by
  have t : active S = (I ∩ active S) ∪ (Iᶜ ∩ active S) := by
    ext a
    by_cases ha : a ∈ I <;> simp [ha]
  rw [t,F.eq,G.eq]
  ext a
  simp only [mem_union,mem_insert,mem_singleton,or_assoc]

/-- The argument uses the supports of the *residual* columns, not membership
of the residual itself in the space of differences. -/
theorem Frame.reconstruct (F : Frame p g) (G : Frame p h)
    (hd : Detects S I) (hc : TensorCutCenter S I D) (hx : x ∈ S)
    {P Q : M K} (he : ∀ a b : Ix, g.sample h (x-D) a b = P a.1 a.2 * Q b.1 b.2)
    (y : Word n) :
    (x-D) y = p.fixed (active S)ᶜ y *
      (F.A * P * F.B.transpose) (y g.i) (y F.j) *
      (G.A * Q * G.B.transpose) (y h.i) (y G.j) := by
  have hl (z : Word n) : slice I z (x-D) ∈ cutSupport S I :=
    mCols_le.mp (residual_le_support hd hc (Finset.Subset.refl _) hx) z
  have hr (z : Word n) : slice Iᶜ z (x-D) ∈ cutSupport S Iᶜ :=
    mCols_le.mp (residual_le_support hd.compl hc.compl (Finset.Subset.refl _) hx) z
  have eq (u v : Word n) : splice Iᶜ u v = splice I v u := by
    funext i
    simp [splice,ite_not]
  have right (a : Ix) : h.read (slice Iᶜ (g.pick a) (x-D)) = P a.1 a.2 • Q := by
    ext i j
    change (x-D) (splice Iᶜ (h.pick (i,j)) (g.pick a)) = _
    rw [eq]
    exact he a (i,j)
  have left : g.read (slice I y (x-D)) =
      (p.fixed (Iᶜ \ active S) y * (G.A * Q * G.B.transpose) (y h.i) (y G.j)) • P := by
    ext i j
    have t := G.read _ (hr (g.pick (i,j))) y
    rw [slice_apply,eq,right,Matrix.mul_smul,Matrix.smul_mul] at t
    change (x-D) (splice I (g.pick (i,j)) y) = _
    rw [t]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  have pieces : p.fixed (active S)ᶜ y =
      p.fixed (I \ active S) y * p.fixed (Iᶜ \ active S) y := by
    have hu : (active S)ᶜ = (I \ active S) ∪ (Iᶜ \ active S) := by
      ext i
      by_cases h : i ∈ I <;> simp [h]
    have hd : Disjoint (I \ active S) (Iᶜ \ active S) :=
      disjoint_left.mpr fun _ a b => mem_compl.mp (mem_sdiff.mp b).1 (mem_sdiff.mp a).1
    unfold Pivot.fixed
    rw [hu,prod_union hd]
  have t := F.read _ (hl y) y
  rw [slice_apply,splice_self,left,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul] at t
  rw [t,pieces]
  ring

theorem Frame.adapt (F : Frame p g) (G : Frame p h)
    (hd : Detects S I) (hc : TensorCutCenter S I D) (hφ : Similitude φ)
    (hs : ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K) :
    ∃ (e : Fin 4 ↪ ι) (U : (i : ι) → Matrix (Fin (n i)) (Fin 2) K),
      (∀ i ∈ Set.range e, LinearIndependent K (U i).col) ∧
      (∀ i ∉ Set.range e, (U i).col 0 ≠ 0) ∧
      S ⊆ (fun z => insertAxes e U z - (-D)) '' model K := by
  obtain ⟨L,R,hL,hR,ht⟩ := det_similitude_two (Similitude_inverse hφ)
  have a := (mem_inter.mp g.hi).1
  have b := F.other
  have c := mem_compl.mp (mem_inter.mp h.hi).1
  have d := mem_compl.mp G.other
  have ik : g.i ≠ h.i := fun e => c (e ▸ a)
  have il : g.i ≠ G.j := fun e => d (e ▸ a)
  have jk : F.j ≠ h.i := fun e => c (e ▸ b)
  have jl : F.j ≠ G.j := fun e => d (e ▸ b)
  have hC := col_mul G.ha hL
  have hD := col_mul G.hb (show R.transpose.det ≠ 0 by rw [det_transpose];exact hR)
  have norm {z : Arr n K} (hz : z ∈ S) {P : M K}
      (hp : square P = g.normalized h φ (z-D)) (y : Word n) :=
    F.reconstruct G hd hc hz (of_normalized hp.symm) y
  rcases ht with t|t
  · obtain ⟨e,U,hu,hv,he⟩ := insert_pair p (F.four G) F.diff ik il jk jl G.diff F.ha F.hb hC hD
    refine ⟨e,U,hu,hv,?_⟩
    intro z hz
    obtain ⟨P,hp,hz'⟩ := hs z hz
    refine ⟨pack (square P),⟨square P,⟨P,hp,rfl⟩,rfl⟩,?_⟩
    change insertAxes e U (pack (square P)) - -D = z
    rw [sub_neg_eq_add,← eq_sub_iff_add_eq,pack_square]
    funext y
    rw [he,norm hz hz' y,t]
    simp only [transpose_mul,transpose_transpose,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  · have hsw : active S = {g.i,F.j,G.j,h.i} := by rw [F.four G,pair_comm h.i]
    obtain ⟨e,U,hu,hv,he⟩ := insert_pair p hsw F.diff il ik jl jk G.diff.symm F.ha F.hb hD hC
    refine ⟨e,U,hu,hv,?_⟩
    intro z hz
    obtain ⟨P,hp,hz'⟩ := hs z hz
    refine ⟨pack (square P),⟨square P,⟨P,hp,rfl⟩,rfl⟩,?_⟩
    change insertAxes e U (pack (square P)) - -D = z
    rw [sub_neg_eq_add,← eq_sub_iff_add_eq,pack_square]
    funext y
    rw [he,norm hz hz' y,t]
    congr 1
    rw [← Matrix.transpose_apply (G.B * R.transpose * (P.det⁻¹ • P) * (G.A * L).transpose) (y h.i) (y G.j)]
    simp only [transpose_mul,transpose_smul,transpose_transpose,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc]

end Grid

/-- The ambient inclusion with independent columns on all four active axes. -/
theorem four_reconstruct (hc : Candidate S) (hd : HighRank S) (ha : (active S).card = 4)
    (hh : 8 ≤ finrank K (diffSpan K S)) :
    ∃ (e : Fin 4 ↪ ι) (L : (i : ι) → Matrix (Fin (n i)) (Fin 2) K) (D : Arr n K),
      (∀ i ∈ Set.range e, LinearIndependent K (L i).col) ∧
      (∀ i ∉ Set.range e, (L i).col 0 ≠ 0) ∧
      S ⊆ (fun x => insertAxes e L x - D) '' model K := by
  obtain ⟨I,hd,l,r,g,h,D,φ,hc,hφ,hs⟩ := four_rigid_detecting hc hd ha hh
  obtain ⟨p⟩ := Grid.pivot_exists hd
  obtain ⟨F⟩ := Grid.frame_exists p g l
  obtain ⟨G⟩ := Grid.frame_exists p h r
  obtain ⟨e,U,hu,hv,he⟩ := F.adapt G hd hc hφ hs
  exact ⟨e,U,-D,hu,hv,he⟩

end IrreducibleTensorCenters
