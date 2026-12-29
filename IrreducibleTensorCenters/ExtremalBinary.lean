module

public import IrreducibleTensorCenters.ExtremalBlock
public import IrreducibleTensorCenters.Tangent
public import IrreducibleTensorCenters.CenterPolar

/-! # The three binary axes and the numerical equality cases -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {D x : Arr n K}

omit [DecidableEq ι] in
theorem sup_dim_ge (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) : 2 ≤ univ.sup n := by
  have e : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := e
  exact (hn i).trans (le_sup (mem_univ i))

omit [DecidableEq ι] in
theorem binary_dims (hn : ∀ i, 2 ≤ n i) (hs : univ.sup n ≤ 2) :
    (∀ i, n i = 2) ∧ 1 + ∑ i, (n i - 1) = Fintype.card ι + 1 := by
  have a : ∀ i, n i = 2 := fun i => le_antisymm
    ((le_sup (f := n) (mem_univ i)).trans hs) (hn i)
  exact ⟨a,by simp [a,add_comm]⟩

omit [DecidableEq ι] in
theorem cap_eight (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) :
    affineCap n ≤ 8 ↔ Fintype.card ι = 3 ∧ ∀ i, n i = 2 := by
  have l := sup_dim_ge hd hn
  unfold affineCap
  constructor
  · intro he
    have b : univ.sup n ≤ 2 := by split at he <;> omega
    exact ⟨by split at he <;> omega,(binary_dims hn b).1⟩
  · rintro ⟨h,d⟩
    have b : univ.sup n ≤ 2 := Finset.sup_le fun i _ => (d i).le
    rw [(binary_dims hn b).2,h]
    simp only [show ¬ 4 ≤ 3 by decide,ite_false]
    omega

omit [DecidableEq ι] in
theorem cap_nine (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) :
    affineCap n = 9 ↔ (∀ i, n i = 2) ∧ 4 ≤ Fintype.card ι ∧ Fintype.card ι ≤ 8 := by
  have l := sup_dim_ge hd hn
  unfold affineCap
  constructor
  · intro he
    have b : univ.sup n ≤ 2 := by split at he <;> omega
    rw [(binary_dims hn b).2] at he
    exact ⟨(binary_dims hn b).1,by split at he <;> omega⟩
  · rintro ⟨d,h,u⟩
    have b : univ.sup n ≤ 2 := Finset.sup_le fun i _ => (d i).le
    rw [(binary_dims hn b).2,ite_eq_left h]
    omega

omit [DecidableEq ι] in
theorem cap_gap (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i) :
    affineCap n = 8 ∨ max (2 * univ.sup n) 8 < affineCap n := by
  have := sup_dim_ge hd hn
  unfold affineCap
  omega

omit [DecidableEq ι] in
theorem binary_dim (h : Fintype.card ι = 3) (hn : ∀ i, n i = 2) :
    finrank K (Arr n K) = 8 := by
  classical
  rw [finrank_pi,Fintype.card_pi]
  simp [hn,h]

theorem binary_low (h : Fintype.card ι = 3) (hn : ∀ i, n i = 2)
    (x : Arr n K) (I : Finset ι) : (flat I x).rank ≤ 2 := by
  have d (J : Finset ι) (hj : J.card ≤ 1) : (flat J x).rank ≤ 2 := by
    have hx : x ∈ diffSpan K Set.univ := by
      simpa using sub_mem_diffSpan K (Set.mem_univ x) (Set.mem_univ (0 : Arr n K))
    apply (rank_le_of_colBlock (X := flat J x) (U := cutSupport (Set.univ : Set (Arr n K)) J)
      (fun b => slice_support hx J b)).trans
    rcases Nat.eq_zero_or_pos J.card with e|e
    · rw [card_eq_zero.mp e]
      exact (cutSupport_empty_le _).trans (by decide)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hj e)
    exact (legDim_le _ i).trans (hn i).le
  by_cases t : I.card ≤ 1
  · exact d I t
  rw [← rank_transpose, ← flat_compl]
  exact d Iᶜ (by rw [card_compl]; omega)

omit [DecidableEq ι] in
theorem binary_full (h : Fintype.card ι = 3) (hn : ∀ i, n i = 2) :
    finrank K (diffSpan K S) = 8 ↔ diffSpan K S = ⊤ := by
  rw [← binary_dim (K := K) h hn,← finrank_top K (Arr n K)]
  exact ⟨fun e => eq_of_le_of_finrank_le le_top e.ge,fun e => by rw [e]⟩

theorem binary_active (h : Fintype.card ι = 3) (hn : ∀ i, n i = 2)
    (e : diffSpan K S = ⊤) : 3 ≤ (active S).card := by
  have he : finrank K (diffSpan K S) ≤ ∏ i ∈ active S, legDim S i :=
    (finrank_mono (diffSpan_le_legBox S)).trans (legBox_bound _)
  rw [(binary_full h hn).mpr e] at he
  have ht : (∏ i ∈ active S, legDim S i) ≤ ∏ _i ∈ active S, 2 :=
    Finset.prod_le_prod fun i _ => (legDim_le S i).trans (hn i).le
  rw [prod_const] at ht
  by_contra! hh
  have hw := Nat.pow_le_pow_right (n := 2) (by decide) (show (active S).card ≤ 2 by omega)
  omega

theorem binary_full_candidate [Infinite K] (h : Fintype.card ι = 3) (hn : ∀ i, n i = 2) :
    Candidate (Set.univ : Set (Arr n K)) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by rw [hn]; decide⟩
  refine ⟨Irred.univ K _,fun _ _ _ _ _ => binary_low h hn _ _,?_⟩
  rintro ⟨D,hD⟩
  exact Tangent.no_center (K := K) (n := n) h.ge (fun i => (hn i).ge)
    ⟨D,fun x _ => hD x (Set.mem_univ _)⟩

theorem tangent_converse (hi : Irred id S) (h : IsTangent (diffSpan K S))
    (hl : max (2 * univ.sup n) 8 < finrank K (diffSpan K S)) : Candidate S := by
  refine ⟨hi,fun _ hx _ hy => h.lowRank _ (sub_mem_diffSpan K hx hy),?_⟩
  rintro ⟨D,hD⟩
  exact (not_lt_of_ge (centered_low_bound hi hD h.lowRank)) hl

end IrreducibleTensorCenters

