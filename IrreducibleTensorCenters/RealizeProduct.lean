module

public import IrreducibleTensorCenters.ExtremalProduct
public import IrreducibleTensorCenters.Coordinates

/-! # Full blocks and the exact detecting rank of the three-factor example -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Submodule Finset

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

omit [Fintype ι] in
theorem part_card (n : ι → ℕ) (I : Finset ι) :
    Fintype.card (Part n I) = ∏ i ∈ I, n i := by
  simp only [Part,Fintype.card_pi,Fintype.card_fin,prod_coe_sort]

theorem rank_bound_full (x : Arr n K) (I : Finset ι) :
    (flat I x).rank ≤ min (∏ i ∈ I, n i) (∏ i ∈ Iᶜ, n i) := by
  rw [← rank_compact,← part_card,← part_card]
  exact le_min (rank_le_card_height _) (rank_le_card_width _)

theorem rank_full_cut (K : Type) [Field K] (n : ι → ℕ) (I : Finset ι) :
    ∃ x : Arr n K, (flat I x).rank = min (∏ i ∈ I, n i) (∏ i ∈ Iᶜ, n i) := by
  classical
  let k := min (∏ i ∈ I, n i) (∏ i ∈ Iᶜ, n i)
  let r := (Fin.castLEEmb (show k ≤ Fintype.card (Part n I) from
    (min_le_left _ _).trans_eq (part_card n I).symm)).trans (Fintype.equivFin _).symm.toEmbedding
  let c := (Fin.castLEEmb (show k ≤ Fintype.card (Part n Iᶜ) from
    (min_le_right _ _).trans_eq (part_card n Iᶜ).symm)).trans (Fintype.equivFin _).symm.toEmbedding
  let x : Arr n K := fun a => if ∃ t, part I a = r t ∧ part Iᶜ a = c t then 1 else 0
  have e : (compactFlat I x).submatrix r c = 1 := by
    ext i j
    simp [compactFlat,x,r.injective.eq_iff,c.injective.eq_iff,one_apply,eq_comm]
  refine ⟨x,le_antisymm (rank_bound_full _ _) ?_⟩
  rw [← rank_compact]
  have l := rank_submatrix_le (compactFlat I x) r c
  rw [e,rank_one,Fintype.card_fin] at l
  exact l

theorem full_leg_eq {S : Set (Arr n K)} (hn : ∀ i, 0 < n i)
    (h : diffSpan K S = ⊤) (i : ι) : legDim S i = n i := by
  apply le_antisymm (legDim_le S i)
  have l := cutSupport_prod_le S univ
  rw [cutSupport_univ,h,finrank_top,finrank_pi,Fintype.card_pi] at l
  simp only [Fintype.card_fin] at l
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (legDim S) (mem_univ i)] at l
  exact Nat.le_of_mul_le_mul_right
    (l.trans (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun j _ => legDim_le S j))))
    (Finset.prod_pos fun j _ => hn j)

theorem realize_product (K : Type) [Field K] [Infinite K] (m : ℕ) (hm : 3 ≤ m) :
    ∃ S : Set (Arr ![m,2,2] K), Candidate S ∧ HighRank S ∧
    (∀ i, legDim S i = ![m,2,2] i) ∧ finrank K (diffSpan K S) = 4 * m ∧
    (∀ x ∈ diffSpan K S, ∀ I, (flat I x).rank ≤ min m 4) ∧
    (∃ x ∈ diffSpan K S, (flat {0} x).rank = min m 4) := by
  let n : Fin 3 → ℕ := ![m,2,2]
  have hn (i : Fin 3) : 2 ≤ n i := by fin_cases i <;> simp [n]; omega
  have he : univ.sup n = m := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.le_sup (f := n) (mem_univ 0))
    fin_cases i <;> simp [n] <;> omega
  obtain ⟨S,hc,hr,hl⟩ := product_example_high K (by decide) hn (he.symm ▸ hm)
  rw [he] at hl
  have hd : finrank K (Arr n K) = 4 * m := by
    rw [finrank_pi,Fintype.card_pi,Fin.prod_univ_three]
    simp only [Fintype.card_fin]
    change m * 2 * 2 = _
    omega
  have hf := eq_top_of_finrank_eq (S := diffSpan K S)
    (le_antisymm (Submodule.finrank_le _) (hd.le.trans hl))
  refine ⟨S,hc,hr,full_leg_eq (n := n) (fun i => Nat.lt_of_lt_of_le (by decide) (hn i)) hf,by rw [hf,finrank_top,hd],?_,?_⟩
  · intro x _ I
    apply le_trans (rank_bound_full x I)
    rcases (by decide : ∀ I : Finset (Fin 3), I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {2} ∨
      I = {0,1} ∨ I = {1,2} ∨ I = {0,2} ∨ I = univ) I with t|t|t|t|t|t|t|t
    all_goals
      subst I
      change min (∏ i ∈ _, n i) (∏ i ∈ _, n i) ≤ _
      simp only [show ({0} : Finset (Fin 3))ᶜ = {1,2} by decide,
        show ({1} : Finset (Fin 3))ᶜ = {0,2} by decide,
        show ({2} : Finset (Fin 3))ᶜ = {0,1} by decide,
        show ({0,1} : Finset (Fin 3))ᶜ = {2} by decide,
        show ({0,2} : Finset (Fin 3))ᶜ = {1} by decide,
        show ({1,2} : Finset (Fin 3))ᶜ = {0} by decide,compl_empty,compl_univ]
      simp [n]
    all_goals omega
  · obtain ⟨x,hx⟩ := rank_full_cut K n {0}
    refine ⟨x,by rw [hf]; exact mem_top,?_⟩
    rw [hx,show ({0} : Finset (Fin 3))ᶜ = {1,2} by decide]
    simp [n]

end IrreducibleTensorCenters
