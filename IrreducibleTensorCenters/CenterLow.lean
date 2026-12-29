module

public import IrreducibleTensorCenters.CenterFrame

/-! # Low-rank direction spaces of centered families -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {D : Arr n K}

theorem centered_low_shape (hi : Irred id S) (hd : IsCenter S D)
    (hl : LowRank (diffSpan K S)) :
    ((active S).card ≤ 3 ∧ ∀ i ∈ active S, legDim S i = 2) ∨
      ((active S).card ≤ 2 ∧ ∃ i ∈ active S, 3 ≤ legDim S i ∧
        ∀ j ∈ active S, j ≠ i → legDim S j = 2) := by
  have nh := highRank_iff.not.mpr (not_not.mpr hl)
  by_cases big : ∃ i ∈ active S, 3 ≤ legDim S i
  · obtain ⟨i,ai,li⟩ := big
    have ac := active_card S {i}
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr ai),card_singleton] at ac
    have nl : ¬ Wide S ({i} : Finset ι)ᶜ := fun h =>
      nh (center_highRank_of_wide hi hd (by omega) (.inr li) h)
    have sm : (({i} : Finset ι)ᶜ ∩ active S).card < 2 := lt_of_not_ge (fun h => nl (.inl h))
    refine .inr ⟨by omega,i,ai,li,?_⟩
    intro j aj ne
    have t : ({i} : Finset ι)ᶜ ∩ active S = {j} := by
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr
        ⟨by simpa,aj⟩)) (by rw [card_singleton]; omega) |>.symm
    have u : finrank K (cutSupport S ({i} : Finset ι)ᶜ) < 3 :=
      lt_of_not_ge (fun h => nl (.inr h))
    rw [cutSupport_active_eq,t] at u
    have d := (mem_filter.mp aj).2
    change legDim S j < 3 at u
    omega
  refine .inl ⟨?_,fun i ai => le_antisymm (Nat.le_of_lt_succ
    (lt_of_not_ge fun h => big ⟨i,ai,h⟩)) (mem_filter.mp ai).2⟩
  by_contra! hg
  obtain ⟨I,s,c⟩ := Finset.exists_subset_card_eq (s := active S) (n := 2) (by omega)
  have ac := active_card S I
  rw [inter_eq_left.mpr s,c] at ac
  exact nh (center_highRank_of_wide hi hd (by omega)
    (I := I) (.inl (by rw [inter_eq_left.mpr s,c])) (.inl (by omega)))

theorem centered_low_bound (hi : Irred id S) (hd : IsCenter S D)
    (hl : LowRank (diffSpan K S)) :
    finrank K (diffSpan K S) ≤ max (2 * univ.sup n) 8 := by
  have e : finrank K (diffSpan K S) ≤ ∏ i ∈ active S, legDim S i := by
    rw [← cutSupport_univ,cutSupport_active_eq,univ_inter]
    exact cutSupport_prod_le _ _
  rcases centered_low_shape hi hd hl with ⟨hc,hb⟩|⟨hc,i,ai,li,hb⟩
  · apply e.trans
    rw [prod_congr rfl hb,prod_const]
    exact (show 2 ^ (active S).card ≤ 2 ^ 3 from Nat.pow_le_pow_right (by decide) hc).trans
      (le_max_right _ _)
  apply e.trans
  rw [← mul_prod_erase _ _ ai,prod_congr (s₁ := (active S).erase i) rfl
    (show ∀ j ∈ (active S).erase i, legDim S j = 2 from fun j hj =>
      hb _ (mem_erase.mp hj).2 (mem_erase.mp hj).1),prod_const,mul_comm]
  have sm : ((active S).erase i).card ≤ 1 := by rw [card_erase_of_mem ai]; omega
  have p : 2 ^ ((active S).erase i).card ≤ 2 := Nat.pow_le_pow_right (by decide) sm
  exact (Nat.mul_le_mul p ((legDim_le S i).trans (le_sup (mem_univ _)))).trans (le_max_left _ _)

end IrreducibleTensorCenters
