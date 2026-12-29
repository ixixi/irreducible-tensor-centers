module

public import IrreducibleTensorCenters.Cross

/-! # The nine-dimensional bound in the four-leg case -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset Two
open scoped Kronecker

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {D x y : Arr n K}

theorem det_smul_ne {M : M K} {t : K} (ht : t ≠ 0) (hm : M.det ≠ 0) :
    (t • M).det ≠ 0 := by
  rw [det_smul]
  exact mul_ne_zero (pow_ne_zero _ ht) hm

theorem not_scalar_scale {P Q : M K} {t u : K} (ht : t ≠ 0)
    (h : ¬ ∃ c : K, P = c • Q) : ¬ ∃ c : K, t • P = c • (u • Q) := by
  rintro ⟨c,e⟩
  exact h ⟨t⁻¹ * (c*u),by rw [mul_smul,mul_smul,← e,inv_smul_smul₀ ht]⟩

/-- A third member avoids the two selected rows and columns. It compares
the determinant products at arbitrary points of the open set. -/
theorem grid_bound (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hn : ¬ IsCenter S D)
    (g : Grid S I) (h : Grid S Iᶜ) : finrank K (diffSpan K S) ≤ 9 := by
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
  have bound := nine_bound P Q hp hq _ (mul_ne_zero (hp w) (hq w)) (fun x => same x w)
    (fun x y => by
      rw [← same x w]
      exact det_product_polar (hp x) (hq x) (hp y) (hq y) (same x y) (cross x y))
  have er : Set.range (fun x => P x ⊗ₖ Q x) = g.cross h '' ((fun x => x-D) '' R) := by
    ext M
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x.val,x.property,rfl⟩,fac x⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨⟨x,hx⟩,(fac ⟨x,hx⟩).symm⟩
  rw [er,diffSpan_image,diffSpan_translate,he] at bound
  have t₀ := g.cross_dim h D
  rw [diffSpan_image,diffSpan_translate] at t₀
  exact t₀.trans bound

theorem four_side_bound (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hn : ¬ IsCenter S D)
    (hl : DoubleSide S I) (hr : DoubleSide S Iᶜ) : finrank K (diffSpan K S) ≤ 9 := by
  obtain ⟨g⟩ := hl.grid
  obtain ⟨h⟩ := hr.grid
  exact grid_bound hi hb hd hc hn g h

end IrreducibleTensorCenters
