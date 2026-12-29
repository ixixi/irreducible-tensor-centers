module

public import IrreducibleTensorCenters.AffineBinary

/-! # Affine spans of rational charts with distinct monomials -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module Submodule Finset

namespace Chart
variable {α σ K V : Type} [Field K] [Fintype α] [Fintype σ] [AddCommGroup V] [Module K V]

def power (e : σ → ℕ) (x : σ → K) := ∏ i, x i ^ e i

theorem poly_power (e : σ → ℕ) : PolyFn id (power e (K := K)) := by
  unfold power
  apply PolyFn.prod
  intro i _
  generalize e i = n
  induction n with
  | zero => simp only [pow_zero];exact .const _
  | succ n ih => simp only [pow_succ];exact ih.mul (.var _)

theorem coeffs [Infinite K] (e : α → σ → ℕ) (he : Function.Injective e)
    (a : α → K) (ha : ∀ x : σ → K, ∑ i, power (e i) x * a i = 0) :
    ∀ i, a i = 0 := by
  classical
  let d (i) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (e i)
  have hd : Function.Injective d := Finsupp.equivFunOnFinite.symm.injective.comp he
  have eq : (∑ i, MvPolynomial.monomial (d i) (a i)) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_sum,map_zero,← ha x]
    apply sum_congr rfl
    intro i _
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),mul_comm]
    rfl
  intro i
  have h := congrArg (fun p : MvPolynomial σ K => p.coeff (d i)) eq
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hd.eq_iff,
    AddMonoidAlgebra.coeff_zero] at h
  simpa using h

theorem span_chart [Infinite K] [FiniteDimensional K V] (e : α → σ → ℕ)
    (he : Function.Injective e) (d : α → K) (C : α → V) (Z : V) (i₀ : α)
    (hC : C i₀ = 0) (hd : d i₀ ≠ 0)
    (f : (σ → K) → K) (hf : ∀ x, f x = ∑ i, power (e i) x * d i)
    (h0 : ∃ x, f x ≠ 0)
    (Y : (σ → K) → V)
    (hY : ∀ x, f x ≠ 0 → f x • (Y x - Z) = ∑ i, power (e i) x • C i) :
    diffSpan K (Y '' {x | f x ≠ 0}) = span K (Set.range C) := by
  let U := span K (Set.range C)
  have mem (x) (hx : f x ≠ 0) : Y x - Z ∈ U := by
    rw [← inv_smul_smul₀ hx (Y x-Z),hY x hx]
    exact U.smul_mem _ (sum_mem (fun i _ => U.smul_mem _ (subset_span ⟨i,rfl⟩)))
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    rw [← sub_sub_sub_cancel_right (Y x) (Y y) Z]
    exact U.sub_mem (mem _ hx) (mem _ hy)
  obtain ⟨z,hz⟩ := h0
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L hL
  let a j := L (C j) - d j * L (Y z-Z)
  have ha (x) (hx : f x ≠ 0) : ∑ i, power (e i) x * a i = 0 := by
    have t := (Submodule.mem_dualAnnihilator _).mp hL _
      (sub_mem_diffSpan K (show Y x ∈ Y '' {x | f x ≠ 0} from ⟨_,hx,rfl⟩) ⟨_,hz,rfl⟩)
    have h := congrArg L (hY x hx)
    rw [map_sum,map_smul,smul_eq_mul] at h
    simp only [map_smul,smul_eq_mul] at h
    simp only [a,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,← hf,← h]
    rw [← mul_sub,← map_sub,sub_sub_sub_cancel_right,t,mul_zero]
  have pf : PolyFn id f := by
    rw [show f = _ from funext hf]
    apply PolyFn.sum
    exact fun i _ => (poly_power _).mul (.const _)
  have pa : PolyFn id (fun x => ∑ i, power (e i) x * a i) := by
    apply PolyFn.sum
    exact fun i _ => (poly_power _).mul (.const _)
  have az : ∀ i, a i = 0 := coeffs e he a (by
    intro x
    by_contra h
    obtain ⟨y,_,hu,hv⟩ := (Irred.univ K σ).meet pf pa ⟨z,Set.mem_univ _,hz⟩ ⟨x,Set.mem_univ _,h⟩
    exact hv (ha y hu))
  have eq : L (Y z-Z) = 0 := by
    have t := az i₀
    simp [a,hC,hd] at t
    simpa using t
  simpa only [a,eq,mul_zero,sub_zero] using az i

theorem irred_chart [Infinite K] {β : Type} (e : α → σ → ℕ)
    (d : α → K) (C : α → β → K) (Z : β → K)
    (f : (σ → K) → K) (hf : ∀ x, f x = ∑ i, power (e i) x * d i)
    (h0 : ∃ x, f x ≠ 0) (Y : (σ → K) → β → K)
    (hY : ∀ x, f x ≠ 0 → f x • (Y x - Z) = ∑ i, power (e i) x • C i) :
    Irred id (Y '' {x | f x ≠ 0}) := by
  have pf : PolyFn id f := by
    rw [show f = _ from funext hf]
    apply PolyFn.sum
    exact fun i _ => (poly_power _).mul (.const _)
  have ir : Irred id {x | f x ≠ 0} := by
    obtain ⟨x,hx⟩ := h0
    simpa using (Irred.univ K σ).open_ne pf ⟨x,Set.mem_univ _,hx⟩
  apply ir.rational
  intro b
  have pg : PolyFn id (fun x => ∑ i, power (e i) x * C i b) := by
    apply PolyFn.sum
    exact fun i _ => (poly_power _).mul (.const _)
  refine ⟨_,_,pg.add (pf.mul (.const (Z b))),pf,?_⟩
  intro x hx
  have hz := congrFun (hY x hx) b
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at hz
  exact ⟨hx,by rw [← hz]; ring⟩

theorem chart_dimension {β : Type} [Fintype β] {r : ℕ} (C : Fin (r+1) → β → K)
    (hc : C 0 = 0) (t : Fin r → β)
    (h : ∀ i j : Fin r, C i.succ (t j) = if i = j then 1 else 0) :
    finrank K (span K (Set.range C)) = r := by
  let V := fun i : Fin r => C i.succ
  have hd : LinearIndependent K V := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hh j
    have hy := congrFun hh (t j)
    simpa [Finset.sum_apply,V,h] using hy
  have e : span K (Set.range C) = span K (Set.range V) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => rw [hc];exact zero_mem _
      | succ i => exact subset_span ⟨i,rfl⟩
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span ⟨i.succ,rfl⟩
  rw [e,finrank_span_eq_card hd,Fintype.card_fin]

end Chart
end IrreducibleTensorCenters
