module

public import IrreducibleTensorCenters.LowBlocks

/-! # The sharp low-rank bound and the boundary of tangent rigidity -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Function Module Submodule LowBlock
variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [DecidableEq ι] [Field K]

/-- Full blocks have both the indicated size and a square obstructing tangent containment. -/
def BlockWitness (K : Type) [Field K] (n : ι → ℕ) (r : ℕ) : Prop :=
  ∃ W : Submodule K (Arr n K), LowRank W ∧ finrank K W = r ∧
    (¬ ∃ U, IsTangent U ∧ W ≤ U) ∧ ¬ ∃ D, IsCenter (↑W : Set (Arr n K)) D

theorem low_blocks (K : Type) [Field K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    BlockWitness K n (2 * univ.sup n) ∧ BlockWitness K n 8 := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,eq⟩ := exists_mem_eq_sup univ univ_nonempty n
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (univ.erase i).card from by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have ij := Ne.symm (mem_erase.mp hj).1
  have ik := Ne.symm (mem_erase.mp hk).1
  obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n i))
    (by rw [Fintype.card_fin]; exact hn i) 0
  obtain ⟨u,hu⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n j))
    (by rw [Fintype.card_fin]; exact hn j) 0
  obtain ⟨t,ht⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin (n k))
    (by rw [Fintype.card_fin]; exact hn k) 0
  have block (A : Finset (Fin (n i))) (B : Finset (Fin (n k)))
      (a : 0 ∈ A) (b : 0 ∈ B) (av : v ∈ A)
      (bk : B = {0,t} ∨ B = {0}) (ai : A = {0,v} ∨ B = {0}) :
      BlockWitness K n (A.card * (2 * B.card)) := by
    let L : BoxSet n := update (update (update (fun _ => {0}) i A) j {0,u}) k B
    have li : L i = A := by simp [L,ij,ik]
    have lj : L j = {0,u} := by simp [L,jk]
    have lk : L k = B := by simp [L]
    have rest (r) (ri : r ≠ i) (rj : r ≠ j) (rk : r ≠ k) : L r = {0} := by
      simp [L,ri,rj,rk]
    have h0 (r) : 0 ∈ L r := by
      by_cases ri : r = i
      · subst r; rwa [li]
      by_cases rj : r = j
      · subst r; simp [lj]
      by_cases rk : r = k
      · subst r; rwa [lk]
      simp [rest r ri rj rk]
    have vi : v ∈ L i := by rwa [li]
    have uj : u ∈ L j := by simp [lj]
    refine ⟨full K L,block_rank h0 rest v u t lj (by rwa [lk]) (by rwa [li,lk]),
      ?_,outside h0 ij vi uj hv hu,no_center h0 ij vi uj hv hu⟩
    have tail : ∏ r ∈ ({i,j,k} : Finset ι)ᶜ, (L r).card = 1 := by
      apply prod_eq_one
      intro r hr
      simp only [mem_compl,mem_insert,mem_singleton,not_or] at hr
      simp [rest r hr.1 hr.2.1 hr.2.2]
    rw [dim,← prod_mul_prod_compl {i,j,k},tail,mul_one,
      prod_insert (by simp [ij,ik]),prod_insert (by simp [jk]),prod_singleton,li,lj,lk,
      card_pair (Ne.symm hu)]
  constructor
  · simpa [eq,mul_comm] using block univ {0} (mem_univ _) (by simp)
      (mem_univ _) (.inr rfl) (.inr rfl)
  · simpa [card_pair (Ne.symm hv),card_pair (Ne.symm ht)] using block {0,v} {0,t}
      (by simp) (by simp) (by simp) (.inl rfl) (.inl rfl)

theorem lowRank_boundary (K : Type) [Field K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) : BlockWitness K n (max (2 * univ.sup n) 8) := by
  obtain ⟨a,b⟩ := low_blocks K hd hn
  rcases le_total (2 * univ.sup n) 8 with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

def coordinateStar (K : Type) [Field K] (n : ι → ℕ) [∀ i, NeZero (n i)] :
    Submodule K (Arr n K) where
  carrier := Tangent.family n K
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b x hx => by simp [a x hx,b x hx]
  smul_mem' := fun t _ a x hx => by simp [a x hx]

theorem coordinateStar_finrank (K : Type) [Field K] (n : ι → ℕ) [∀ i, NeZero (n i)] :
    finrank K (coordinateStar K n) = 1 + ∑ i, (n i - 1) := by
  let f : coordinateStar K n →ₗ[K] (CutWords.StarIndex n → K) :=
    { toFun := fun w p => w.val (CutWords.starWord p)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    funext x
    by_cases h : Tangent.Sparse x
    · obtain ⟨p,rfl⟩ := CutWords.starWord_of_sparse x h
      exact congrFun hw p
    exact w.property x h
  refine le_antisymm ?_ ?_
  · simpa only [finrank_pi,CutWords.card_starIndex] using
      LinearMap.finrank_le_finrank_of_injective hi
  rw [← diffSpan_submodule (coordinateStar K n)]
  exact Tangent.lower

theorem lowRank_maximum (K : Type) [Field K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    IsGreatest {r : ℕ | ∃ W : Submodule K (Arr n K), LowRank W ∧ finrank K W = r}
      (lowCap n) := by
  refine ⟨?_,?_⟩
  · let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
    unfold lowCap
    rcases le_total (1 + ∑ i, (n i - 1)) (max (2 * univ.sup n) 8) with h|h
    · obtain ⟨W,hW,e,-⟩ := lowRank_boundary K hd hn
      exact ⟨W,hW,e.trans (max_eq_right h).symm⟩
    · exact ⟨coordinateStar K n,fun _ hw => Tangent.rank hw,
        (coordinateStar_finrank K n).trans (max_eq_left h).symm⟩
  · rintro _ ⟨W,hW,rfl⟩
    exact lowRank_sharp hd hn W hW

theorem lowRank_attained (K : Type) [Field K] [Infinite K] (hd : 3 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    ∃ W : Submodule K (Arr n K), Candidate (↑W : Set (Arr n K)) ∧ finrank K W = lowCap n := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  unfold lowCap
  rcases le_total (1 + ∑ i, (n i - 1)) (max (2 * univ.sup n) 8) with h|h
  · obtain ⟨W,hW,e,_,hnc⟩ := lowRank_boundary K hd hn
    exact ⟨W,⟨irred_submodule W,fun _ hx _ hy => hW _ (W.sub_mem hx hy),hnc⟩,
      e.trans (max_eq_right h).symm⟩
  · exact ⟨coordinateStar K n,⟨Tangent.irred,Tangent.cond,Tangent.no_center hd hn⟩,
      (coordinateStar_finrank K n).trans (max_eq_left h).symm⟩

end IrreducibleTensorCenters
