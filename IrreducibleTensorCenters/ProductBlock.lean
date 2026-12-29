module

public import IrreducibleTensorCenters.ExtremalConverse

/-! # The full affine block in the specified columns of a product family -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.ProductFrame
open Matrix Module Submodule Finset Two Function
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {D : Arr n K}
variable (C : ProductFrame n K)

/-- All slices can be prescribed independently, using the very same columns
and fixed factors that appear in the formula for the family. -/
def block : Matrix (Fin (n C.i)) Ix K →ₗ[K] Arr n K where
  toFun X y := C.fixed y *
    (C.A * Matrix.of (fun a b => X (y C.i) (a,b)) * C.B.transpose) (y C.j) (y C.k)
  map_add' X Y := by
    funext y
    simp [Matrix.mul_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' c X := by
    funext y
    simp [Matrix.mul_apply]
    ring

theorem block_outer (u : Fin (n C.i) → K) (P : M K) :
    C.block (ProductReading.outer u P) = C.point u P := by
  funext y
  change C.fixed y * (C.A * (u (y C.i) • P) * C.B.transpose) (y C.j) (y C.k) = _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,point]
  ring

theorem block_injective : Injective C.block := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro X hx
  ext r t
  obtain ⟨b,hb⟩ := C.nonzero_word (u := Pi.single r 1) (by
    intro h
    simpa using congrFun h r)
  have hf := right_ne_zero_of_mul hb
  let P : M K := Matrix.of (fun a c => X r (a,c))
  have he : C.A * P * C.B.transpose = 0 := by
    ext a c
    let z := update (update (update b C.i r) C.j a) C.k c
    have eq : C.fixed z = C.fixed b := by
      refine prod_congr rfl fun t ht => ?_
      simp only [mem_compl,mem_insert,mem_singleton,not_or] at ht
      simp [z,ht.1,ht.2.1,ht.2.2]
    have t := congrFun hx z
    change C.fixed z * (C.A * Matrix.of (fun i j => X (z C.i) (i,j)) *
      C.B.transpose) (z C.j) (z C.k) = 0 at t
    rw [eq] at t
    simpa [z,C.ij,C.ik,C.jk,P] using (mul_eq_zero.mp t).resolve_left hf
  have hz : P = 0 := by
    by_contra ne
    have hr := rank_pos_of_ne_zero ne
    rw [← C.matrix_rank P,he,rank_zero] at hr
    omega
  exact congrArg (fun Y : M K => Y t.1 t.2) hz

theorem block_dim : finrank K C.block.range = 4 * univ.sup n := by
  rw [LinearMap.finrank_range_of_inj C.block_injective]
  simp [finrank_matrix,Ix,C.full,Nat.mul_comm]

theorem spans_iff (hs : C.contains S D) :
    diffSpan K S = C.block.range ↔ finrank K (diffSpan K S) = 4 * univ.sup n := by
  refine ⟨fun h => h.symm ▸ C.block_dim,fun h => eq_of_le_of_finrank_le ?_ (C.block_dim.trans h.symm).le⟩
  have mem (x) (hx : x ∈ S) : x - D ∈ C.block.range := by
    obtain ⟨u,P,e⟩ := hs x hx
    exact ⟨_,(C.block_outer u P).trans e.symm⟩
  apply span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [← sub_sub_sub_cancel_right x y D]
  exact C.block.range.sub_mem (mem x hx) (mem y hy)

theorem spanning_properties (hs : C.contains S D) (h : diffSpan K S = C.block.range) :
    ConditionB S ∧
    (∃ x ∈ diffSpan K S, (flat {C.i} x).rank = 3) ∧
    (∀ Z, (∀ x ∈ S, (flat {C.i} (x-D) - Z).rank ≤ 1) ↔ Z = 0) :=
  C.full_properties hs ((C.spans_iff hs).mp h)

end IrreducibleTensorCenters.ProductFrame

namespace IrreducibleTensorCenters
open Module Finset
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)}

theorem placed_product_span_iff :
    PlacedProduct S ↔ ∃ C : ProductFrame n K, ∃ D,
      C.contains S D ∧ diffSpan K S = C.block.range ∧ C.witness S D := by
  constructor
  · rintro ⟨hh,C,D,hs,hw⟩
    exact ⟨C,D,hs,(C.spans_iff hs).mpr hh,hw⟩
  · rintro ⟨C,D,hs,hh,hw⟩
    exact ⟨(C.spans_iff hs).mp hh,C,D,hs,hw⟩

end IrreducibleTensorCenters
