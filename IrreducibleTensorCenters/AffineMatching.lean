module

public import IrreducibleTensorCenters.AffineLead
public import IrreducibleTensorCenters.AffineCompress
public import IrreducibleTensorCenters.MatrixMinors
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A matching of leading words forces a rank-three minor -/

@[expose] public section
noncomputable section

namespace IrreducibleTensorCenters
namespace CutWords

open Equiv Finset

variable {ι K : Type} {n : ι → ℕ} [Field K]

private abbrev P := Equiv.Perm (Fin 3)
private def p₁ : P := Equiv.swap 0 1
private def p₂ : P := Equiv.swap 0 2
private def p₃ : P := Equiv.swap 1 2
private def p₄ : P := p₁ * p₃
private def p₅ : P := p₃ * p₁

private def mixed {V : Type} [AddCommGroup V] (f : V → K) (u : Fin 3 → V) :=
  f (u 0 + u 1 + u 2) - f (u 0 + u 1) - f (u 0 + u 2) - f (u 1 + u 2)
    + f (u 0) + f (u 1) + f (u 2)

private theorem polarize {V : Type} [AddCommGroup V] [Module K V]
    (g : Fin 3 → V →ₗ[K] K) (u : Fin 3 → V) :
    mixed (fun z => ∏ i, g i z) u =
    let q (τ : P) := ∏ i, g i (u (τ i))
    q 1 + q p₁ + q p₂ + q p₃ + q p₄ + q p₅ := by
  have a : p₁ 2 = 2 := rfl
  have b : p₂ 1 = 1 := rfl
  have c : p₃ 0 = 0 := rfl
  dsimp only
  simp only [mixed, Fin.prod_univ_three, map_add, Perm.one_apply, p₄, p₅,
    Perm.mul_apply, a, b, c]
  simp only [p₁, p₂, p₃, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [show (Equiv.swap (0 : Fin 3) 1) 2 = 2 from a, show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from c]
  ring

variable [LinearOrder ι] [Fintype ι]

omit [Fintype ι] in
private theorem weight_sum (I : Finset ι) (x : Fin 3 → Word n) (σ : P) :
    ∑ i, wordWeight (splice I (x (σ i)) (x i)) = ∑ i, wordWeight (x i) := by
  apply ofLex.injective
  funext j
  have eq := Equiv.sum_comp σ (fun i => (x i j).val)
  by_cases hj : j ∈ I
  · simpa only [Fin.sum_univ_three, ofLex_add, Pi.add_apply, wordWeight,
      ofLex_toLex, splice, ite_eq_left hj] using eq
  · simp only [Fin.sum_univ_three, ofLex_add, Pi.add_apply, wordWeight, ofLex_toLex,
      splice, ite_eq_right hj]

private theorem monomial (I : Finset ι) (x : Fin 3 → Word n) (u : Fin 3 → Arr n K)
    (hu : ∀ i, Leads (u i) (x i)) (hr : Separates I x) (hc : Separates Iᶜ x)
    (σ τ : P) (h : (∏ i, u (τ i) (splice I (x (σ i)) (x i))) ≠ 0) :
    σ = 1 ∧ τ = 1 := by
  have hle := fun i hi => (hu (τ i)).2 _ (prod_ne_zero_iff.mp h i hi)
  have heq := (sum_eq_sum_iff_of_le hle).mp
    ((Equiv.sum_comp τ (fun i => wordWeight (x i))).trans (weight_sum I x σ).symm)
  have hw (i) : x (τ i) = splice I (x (σ i)) (x i) :=
    wordWeight_injective (heq i (mem_univ i))
  have ht (i) : τ i = i := hc _ _ (fun j hj => by
    rw [hw i]
    simp only [splice, ite_eq_right (mem_compl.mp hj)])
  refine ⟨Perm.ext (fun i => ?_), Perm.ext ht⟩
  apply hr
  intro j hj
  simpa only [ht, splice, ite_eq_left hj, Perm.one_apply] using congrFun (hw i).symm j

private theorem one_term (I : Finset ι) (x : Fin 3 → Word n) (u : Fin 3 → Arr n K)
    (hu : ∀ i, Leads (u i) (x i)) (hr : Separates I x) (hc : Separates Iᶜ x) (σ : P) :
    mixed (fun z => ∏ i, z (splice I (x (σ i)) (x i))) u =
    if σ = 1 then ∏ i, u i (x i) else 0 := by
  let g (i : Fin 3) := LinearMap.proj (R := K) (φ := fun _ : Word n => K)
    (splice I (x (σ i)) (x i))
  have van (τ : P) (ht : τ ≠ 1) : (∏ i, g i (u (τ i))) = 0 := by
    by_contra h
    exact ht (monomial I x u hu hr hc σ τ h).2
  change mixed (fun z => ∏ i, g i z) u = _
  rw [polarize g u]
  dsimp only
  rw [van p₁ (by decide), van p₂ (by decide), van p₃ (by decide),
    van p₄ (by decide), van p₅ (by decide)]
  simp only [add_zero]
  split <;> rename_i e
  · subst σ
    simp [g]
  · by_contra h
    exact e (monomial I x u hu hr hc σ 1 h).1

/-- Polarization by finite differences works even in characteristics two and three. -/
theorem noThree_leads_at (W : Submodule K (Arr n K)) (I : Finset ι)
    (h : ∀ w ∈ W, (flat I w).rank ≤ 2) :
    ∀ x : Fin 3 → Word n, (∀ i, x i ∈ leads W) → ¬ (Separates I x ∧ Separates Iᶜ x) := by
  rintro x hx ⟨hr,hc⟩
  choose u hw hu using (fun i => mem_leads.mp (hx i))
  let d (z : Arr n K) := ((flat I z).submatrix x x).det
  have hd (z : Arr n K) (hz : z ∈ W) : d z = 0 :=
    (rank_le_iff_minors _ 2).mp (h z hz) x x
  have hz : mixed d u = 0 := by
    simp only [mixed, hd _ (W.add_mem (W.add_mem (hw 0) (hw 1)) (hw 2)),
      hd _ (W.add_mem (hw 0) (hw 1)), hd _ (W.add_mem (hw 0) (hw 2)),
      hd _ (W.add_mem (hw 1) (hw 2)), hd _ (hw 0), hd _ (hw 1), hd _ (hw 2),
      sub_zero, add_zero]
  have he : mixed d u = ∑ σ : P, ((Perm.sign σ : ℤ) : K) *
      mixed (fun z => ∏ i, z (splice I (x (σ i)) (x i))) u := by
    simp only [mixed, d, Matrix.det_apply', Matrix.submatrix_apply, flat_apply, mul_add,
      mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [he] at hz
  simp_rw [one_term I x u hu hr hc] at hz
  have nz : (∏ i, u i (x i)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (hu i).1)
  exact nz (by simpa using hz)

theorem noThree_leads (W : Submodule K (Arr n K)) (h : LowRank W) :
    NoThree (leads W) :=
  fun I x hx hr hc => noThree_leads_at W I (fun w hw => h w hw I) x hx ⟨hr,hc⟩

end CutWords
end IrreducibleTensorCenters
