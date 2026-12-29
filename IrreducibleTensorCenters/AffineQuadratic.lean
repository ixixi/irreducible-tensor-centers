module

public import IrreducibleTensorCenters.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Module

/-! # Quadratic maps on a totally isotropic subspace -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
namespace Quad

open Module Submodule

variable {U V K α : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

theorem four [FiniteDimensional K U] (B : LinearMap.BilinForm K U)
    (hn : B.Nondegenerate) (hd : finrank K U = 8) (f : α → U)
    (h : ∀ a b, B (f a) (f b) = 0) : finrank K (span K (Set.range f)) ≤ 4 := by
  let W := span K (Set.range f)
  have hle : W ≤ B.orthogonal W := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    induction hy using span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      exact h b a
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul c x _ hx => simp [hx]
  have le := finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal hn,hd] at le
  change finrank K W ≤ 4
  omega

private theorem span_four [FiniteDimensional K U] (W : Submodule K U)
    (hw : finrank K W ≤ 4) : ∃ b : Fin 4 → U, W ≤ span K (Set.range b) := by
  let B := finBasis K W
  let i : Fin (finrank K W) → Fin 4 := Fin.castLE hw
  let b : Fin 4 → U := Function.extend i (fun j => (B j).val) (fun _ => 0)
  have hh (j) : b (i j) = (B j).val := (Fin.castLE_injective hw).extend_apply _ _ _
  refine ⟨b,?_⟩
  intro x hx
  have hz : (∑ j, B.repr ⟨x,hx⟩ j • (B j).val) = x := by
    simpa only [map_sum,map_smul,coe_subtype] using congrArg W.subtype (B.sum_repr ⟨x,hx⟩)
  rw [← hz]
  apply sum_mem
  intro j _
  apply Submodule.smul_mem
  exact subset_span ⟨i j,hh j⟩

set_option maxHeartbeats 1000000 in
/-- The quadratic image of a space of dimension at most four is spanned
by ten vectors, without division by two. -/
theorem ten [FiniteDimensional K U] (F : U →ₗ[K] U →ₗ[K] V)
    (W : Submodule K U) (hw : finrank K W ≤ 4) :
    ∃ Z : Submodule K V, finrank K Z ≤ 10 ∧ ∀ x ∈ W, F x x ∈ Z := by
  obtain ⟨b,hb⟩ := span_four W hw
  let d (i j : Fin 4) := F (b i) (b j)
  let g : Fin 10 → V := ![d 0 0,d 1 1,d 2 2,d 3 3,
    d 0 1 + d 1 0,d 0 2 + d 2 0,d 0 3 + d 3 0,
    d 1 2 + d 2 1,d 1 3 + d 3 1,d 2 3 + d 3 2]
  refine ⟨span K (Set.range g),?_,?_⟩
  · exact (finrank_range_le_card (R := K) g).trans (Fintype.card_fin 10).le
  intro x hx
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun K).mp (hb hx)
  apply (mem_span_range_iff_exists_fun K).mpr
  refine ⟨![a 0 * a 0,a 1 * a 1,a 2 * a 2,a 3 * a 3,
    a 0 * a 1,a 0 * a 2,a 0 * a 3,a 1 * a 2,a 1 * a 3,a 2 * a 3],?_⟩
  simp [Fin.sum_univ_succ, g,d, map_add, map_smul]
  module

/-- Adjoining the constant coordinate turns a bound on a span into a
bound on its affine directions. -/
theorem drop_one [FiniteDimensional K V] (S : Set V) (Z : Submodule K (V × K))
    (hz : finrank K Z ≤ 10) (h : ∀ x ∈ S, (x,(1 : K)) ∈ Z) :
    finrank K (diffSpan K S) ≤ 9 := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    let L := LinearMap.inl K V K
    have hlt : (diffSpan K S).map L < Z := by
      refine lt_of_le_not_ge ?_ ?_
      · rw [map_le_iff_le_comap]
        apply span_le.mpr
        rintro _ ⟨a,ha,b,hb,rfl⟩
        have e : (a,(1 : K)) - (b,1) = L (a-b) := by
          apply Prod.ext
          · rfl
          · exact sub_self _
        rw [SetLike.mem_coe, mem_comap, ← e]
        exact Z.sub_mem (h a ha) (h b hb)
      · intro hle
        obtain ⟨y,_,hy⟩ := hle (h x hx)
        exact zero_ne_one (congrArg Prod.snd hy : (0 : K) = 1)
    have hdim := finrank_lt_finrank_of_lt hlt
    rw [← (equivMapOfInjective L LinearMap.inl_injective (diffSpan K S)).finrank_eq] at hdim
    omega
  · have e : diffSpan K S = ⊥ := by
      apply eq_bot_iff.mpr
      apply span_le.mpr
      rintro _ ⟨x,hx,_⟩
      exact (hs ⟨x,hx⟩).elim
    rw [e]
    simp

end Quad
end IrreducibleTensorCenters
