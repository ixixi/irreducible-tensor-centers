module

public import IrreducibleTensorCenters.Exchange
import Mathlib.Tactic.FieldSimp

/-! # Pure tensors, including the zero tensor -/

@[expose] public section
namespace IrreducibleTensorCenters

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι] {n : ι → ℕ}

/-- Every cut has rank at most one exactly for a single coordinate product
times a scalar. The scalar allows zero factors and the empty product. -/
theorem simple_iff (t : Arr n K) :
    IsSimple t ↔ ∃ c : K, ∃ v : (i : ι) → Fin (n i) → K, ∀ x, t x = c * ∏ i, v i (x i) := by
  constructor
  · intro h
    by_cases ht : t = 0
    · exact ⟨0,fun _ _ => 0,fun x => by simp [ht]⟩
    obtain ⟨a,ha⟩ := Function.ne_iff.mp ht
    change t a ≠ 0 at ha
    let v := fun i (u : Fin (n i)) => t (Function.update a i u) / t a
    refine ⟨t a,v,fun x => ?_⟩
    have aux (I : Finset ι) : t (splice I x a) = t a * ∏ i ∈ I, v i (x i) := by
      induction I using Finset.induction_on with
      | empty =>
        have e : splice ∅ x a = a := by funext j; simp [splice]
        simp [e]
      | @insert i I hi ih =>
        have e₁ : splice {i} (splice (insert i I) x a) a = Function.update a i (x i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [splice]
          · simp [splice,hj]
        have e₂ : splice {i} a (splice (insert i I) x a) = splice I x a := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [splice,hi]
          · simp [splice,hj]
        have e := rank_one_iff_exchange.mp (h {i}) (splice (insert i I) x a) a
        rw [e₁,e₂,ih] at e
        rw [Finset.prod_insert hi]
        unfold v at *
        apply mul_right_cancel₀ ha
        rw [e]
        field_simp
    have e : splice Finset.univ x a = x := by funext j; simp [splice]
    simpa only [e] using aux Finset.univ
  · rintro ⟨c,v,h⟩ I
    apply rank_one_iff_exchange.mpr
    intro a b
    rw [h,h,h,h,mul_mul_mul_comm c _ c _,mul_mul_mul_comm c _ c _,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ I <;> simp [splice,hj,mul_comm]

end IrreducibleTensorCenters
end
