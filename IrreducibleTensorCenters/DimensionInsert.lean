module

public import IrreducibleTensorCenters.DimensionTable
public import IrreducibleTensorCenters.AxisEquivalence

/-! # Simultaneous transport of closure and affine dimensions -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module Submodule Finset Function
open scoped ENat
variable {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ]
variable {n : ι → ℕ} {m : κ → ℕ}

theorem dimensions_image {S : Set (Arr n K)} (hi : Irred id S)
    (L : Arr n K →ₗ[K] Arr m K) (h : Injective L) :
    familyDim id (L '' S) = familyDim id S ∧
    finrank K (diffSpan K (L '' S)) = finrank K (diffSpan K S) := by
  classical
  refine ⟨hi.dim_linear_diff L (fun x _ e => h (e.trans (map_zero L).symm)),?_⟩
  rw [diffSpan_image]
  exact (Submodule.equivMapOfInjective L h (diffSpan K S)).finrank_eq.symm

namespace FixedInsertion
variable [DecidableEq κ] (e : ι ↪ κ) (v : (i : κ) → Fin (m i) → K)

def insertFactors : Arr (fun i => m (e i)) K →ₗ[K] Arr m K where
  toFun x y := x (fun i => y (e i)) * ∏ j ∈ (univ.image e)ᶜ, v j (y j)
  map_add' x y := by ext; simp [add_mul]
  map_smul' c x := by ext; simp [mul_assoc]

theorem injective (hv : ∀ j ∉ Set.range e, v j ≠ 0) :
    Injective (insertFactors e v) := by
  classical
  intro x y he
  funext a
  have h (j : κ) : ∃ z : Fin (m j), (∀ (i : ι) (h : e i = j),
      z = Fin.cast (congrArg m h) (a i)) ∧ (j ∉ Set.range e → v j z ≠ 0) := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨a i,fun k hk => by obtain rfl := e.injective hk; rfl,
        fun t => (t ⟨_,rfl⟩).elim⟩
    · obtain ⟨z,hz⟩ := Function.ne_iff.mp (hv j hj)
      exact ⟨z,fun i h => (hj ⟨i,h⟩).elim,fun _ => hz⟩
  choose z hz using h
  have ht : ∏ j ∈ (univ.image e)ᶜ, v j (z j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => (hz j).2 (by simpa using hj)
  have eq : (fun i => z (e i)) = a := funext fun i => (hz (e i)).1 i rfl
  have := congrFun he z
  simp only [insertFactors,LinearMap.coe_mk,AddHom.coe_mk,eq] at this
  exact mul_right_cancel₀ ht this

theorem dimensions {S : Set (Arr (fun i => m (e i)) K)} (hi : Irred id S)
    (hv : ∀ j ∉ Set.range e, v j ≠ 0) {d : WithBot ℕ∞} {r : ℕ}
    (vals : familyDim id S = d ∧ finrank K (diffSpan K S) = r) :
    familyDim id (insertFactors e v '' S) = d ∧
      finrank K (diffSpan K (insertFactors e v '' S)) = r := by
  obtain ⟨a,b⟩ := dimensions_image hi _ (injective e v hv)
  exact ⟨a.trans vals.1,b.trans vals.2⟩

/-- The original family may also be placed in arbitrary independent columns of
the used axes. The lengths on unused axes need not agree. -/
theorem placed [DecidableEq ι] {S : Set (Arr n K)} (hi : Irred id S)
    (A : ∀ i, Matrix (Fin (m (e i))) (Fin (n i)) K)
    (ha : ∀ i, Injective (A i).mulVec) (hv : ∀ j ∉ Set.range e, v j ≠ 0)
    {d : WithBot ℕ∞} {r : ℕ}
    (vals : familyDim id S = d ∧ finrank K (diffSpan K S) = r) :
    let F := (insertFactors e v).comp (axisMap (Equiv.refl ι) A)
    familyDim id (F '' S) = d ∧ finrank K (diffSpan K (F '' S)) = r := by
  intro F
  have inj : Injective F := (injective e v hv).comp (axisMap_injective (Equiv.refl ι) A ha)
  have h := dimensions_image hi F inj
  exact ⟨h.1.trans vals.1,h.2.trans vals.2⟩

end FixedInsertion
end IrreducibleTensorCenters
