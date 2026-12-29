module

public import IrreducibleTensorCenters.Patch

/-! # A crossed flattening on a product of sampling grids -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset Two
open scoped Kronecker

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {D x : Arr n K}

namespace Grid

variable (g : Grid S I) (h : Grid S Iᶜ)

/-- The two row indices correspond to the two selected legs. -/
def cross : Arr n K →ₗ[K] Matrix Ix Ix K where
  toFun t := Matrix.of fun a b =>
    t (splice I (g.pick (a.1,b.1)) (h.pick (a.2,b.2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cross_submatrix (t : Arr n K) :
    g.cross h t = (flat {g.i,h.i} t).submatrix
      (fun a => splice I (g.r a.1) (h.r a.2)) (fun b => splice I (g.s b.1) (h.s b.2)) := by
  ext a b
  change t (splice I (g.pick (a.1,b.1)) (h.pick (a.2,b.2))) = t _
  congr 1
  funext j
  have hg := (mem_inter.mp g.hi).1
  have hh := mem_compl.mp (mem_inter.mp h.hi).1
  by_cases hj : j = g.i
  · subst j; simp [pick,splice,hg]
  by_cases hk : j = h.i
  · subst j; simp [pick,splice,hh]
  by_cases he : j ∈ I <;> simp [pick,splice,he,hj,hk]

theorem cross_injective (hx : x ∈ diffSpan K S) (hz : g.cross h x = 0) : x = 0 := by
  have e : (flat I x).submatrix g.pick h.pick = 0 := by
    ext a b
    exact congrArg (fun M : Matrix Ix Ix K => M (a.1,b.1) (a.2,b.2)) hz
  have he : mCols (flat I x).transpose ≤ cutSupport S Iᶜ := by
    rw [← flat_compl]
    exact mCols_le.mpr (fun b => slice_support hx _ b)
  have t := rank_sample g.samples h.samples (M := flat I x)
    (mCols_le.mpr (fun b => slice_support hx _ b)) he
  by_contra hn
  rw [e,rank_zero] at t
  have r := rank_pos_flat I hn
  omega

theorem cross_dim (D : Arr n K) :
    finrank K (diffSpan K S) ≤ finrank K (diffSpan K (g.cross h '' ((fun x => x - D) '' S))) := by
  rw [diffSpan_image,diffSpan_translate]
  let L := (g.cross h).domRestrict (diffSpan K S)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (g.cross_injective h x.property hx)
  have hd := LinearMap.finrank_range_of_inj hinj
  rw [← hd]
  exact finrank_mono fun y hy => by
    obtain ⟨x,rfl⟩ := hy
    exact ⟨x.val,x.property,rfl⟩

theorem cross_bounded (hb : ConditionB S) (D : Arr n K)
    {x y : Arr n K} (hx : x ∈ S) (hy : y ∈ S) :
    (g.cross h (x-D) - g.cross h (y-D)).rank ≤ 2 := by
  rw [← map_sub,sub_sub_sub_cancel_right,cross_submatrix]
  exact (rank_submatrix_le _ _ _).trans (hb _ hx _ hy _)

def pivot (I : Finset ι) (a b : Word n) (x : Arr n K) := x (splice I a b)

theorem pivot_ne {a b : Word n} (hr : (flat I x).rank ≤ 1)
    (hp : (g.raw b x).det ≠ 0) (hq : (h.raw a x).det ≠ 0) : pivot I a b x ≠ 0 := by
  intro hz
  have e : ∀ r s, x (splice I r s) * x (splice I a b) =
      x (splice I r b) * x (splice Iᶜ s a) := by
    intro r s
    rw [rank_one_iff_exchange.mp hr]
    have l : splice I (splice I r s) (splice I a b) = splice I r b := by
      funext j;by_cases hj : j ∈ I <;> simp [splice,hj]
    have m : splice I (splice I a b) (splice I r s) = splice Iᶜ s a := by
      funext j;by_cases hj : j ∈ I <;> simp [splice,hj]
    rw [l,m]
  obtain ⟨r,hr'⟩ : ∃ r, x (splice I r b) ≠ 0 := by
    by_contra! ht
    exact g.slice_ne hp (funext ht)
  apply h.slice_ne hq
  funext s
  have t := e r s
  unfold pivot at hz
  rw [hz,mul_zero] at t
  exact (mul_eq_zero.mp t.symm).resolve_left hr'

theorem factor {a b : Word n} (hr : (flat I x).rank ≤ 1) (hz : pivot I a b x ≠ 0) :
    g.cross h x = (g.raw b x) ⊗ₖ ((pivot I a b x)⁻¹ • h.raw a x) := by
  ext u v
  let r := g.pick (u.1,v.1)
  let s := h.pick (u.2,v.2)
  change x (splice I r s) = x (splice I r b) * ((pivot I a b x)⁻¹ * x (splice Iᶜ s a))
  have l : splice I (splice I r s) (splice I a b) = splice I r b := by
    funext j;by_cases hj : j ∈ I <;> simp [splice,hj]
  have m : splice I (splice I a b) (splice I r s) = splice Iᶜ s a := by
    funext j;by_cases hj : j ∈ I <;> simp [splice,hj]
  have t := rank_one_iff_exchange.mp hr (splice I r s) (splice I a b)
  rw [l,m] at t
  unfold pivot at hz ⊢
  rw [mul_left_comm, ← t, mul_comm (x (splice I r s)),inv_mul_cancel_left₀ hz]

end Grid
end IrreducibleTensorCenters
