module

public import IrreducibleTensorCenters.Tensor
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Leading words of a tensor space in an arbitrary ordered product basis. -/

@[expose] public section
namespace IrreducibleTensorCenters

variable {ι K : Type} {n : ι → ℕ} [Field K]

/-- The lexicographic weight records the full word. Its additivity across
cuts lets us distinguish a single monomial in a mixed determinant. -/
def wordWeight (x : Word n) : Lex (ι → ℕ) := toLex (fun i => (x i).val)

theorem wordWeight_injective : Function.Injective (wordWeight (n := n)) := by
  intro x y h
  funext i
  exact Fin.ext (congrFun (toLex.injective h) i)

variable [LinearOrder ι] [Fintype ι]

def Leads (u : Arr n K) (x : Word n) : Prop :=
  u x ≠ 0 ∧ ∀ y, u y ≠ 0 → wordWeight x ≤ wordWeight y

noncomputable def leads (W : Submodule K (Arr n K)) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (fun x => ∃ u ∈ W, Leads u x)

@[simp] theorem mem_leads {W : Submodule K (Arr n K)} {x : Word n} :
    x ∈ leads W ↔ ∃ u ∈ W, Leads u x := by
  classical
  simp [leads]

theorem exists_lead {u : Arr n K} (h : u ≠ 0) : ∃ x, Leads u x := by
  classical
  let s := Finset.univ.filter (fun x => u x ≠ 0)
  have hs : s.Nonempty := by
    by_contra he
    exact h (funext fun x => by
      by_contra hx
      exact he ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image wordWeight hs
  exact ⟨x, (Finset.mem_filter.mp hx).2, fun y hy => hmin y (by simp [s, hy])⟩

/-- Restriction to leading positions separates the vectors of the space. -/
theorem finrank_le_card_leads (W : Submodule K (Arr n K)) :
    Module.finrank K W ≤ (leads W).card := by
  let f : W →ₗ[K] (↥(leads W) → K) :=
    { toFun := fun u x => u.val x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    change u.val = 0
    by_contra h
    obtain ⟨x, hx⟩ := exists_lead h
    exact hx.1 (congrFun hu ⟨x, mem_leads.mpr ⟨u, u.property, hx⟩⟩)
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hi

end IrreducibleTensorCenters
