module

public import IrreducibleTensorCenters.SupportDimension
public import IrreducibleTensorCenters.AffineLead
public import IrreducibleTensorCenters.AffineCompress
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-! # Reading effective dimensions from small deletions -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset CutWords

variable {ι K : Type} [Field K] {n : ι → ℕ} {S : Set (Arr n K)}
variable {I J : Finset ι}

section Ordered
variable [LinearOrder ι] [Fintype ι]

omit [Fintype ι] in
private theorem perm_weight (J : Finset ι) (x : Fin 3 → Word n) (σ : Equiv.Perm (Fin 3)) :
    ∑ i, wordWeight (splice J (x (σ i)) (x i)) = ∑ i, wordWeight (x i) := by
  apply ofLex.injective
  funext j
  have eq := Equiv.sum_comp σ (fun i => (x i j).val)
  by_cases hj : j ∈ J
  · simpa only [Fin.sum_univ_three, ofLex_add, Pi.add_apply, wordWeight,
      ofLex_toLex, splice, ite_eq_left hj] using eq
  · simp only [Fin.sum_univ_three, ofLex_add, Pi.add_apply, wordWeight, ofLex_toLex,
      splice, ite_eq_right hj]

/-- Three distinct projected leading words give three independent slices. -/
theorem three_le_support (hj : J ⊆ I) (x : Fin 3 → Word n)
    (hx : ∀ i, x i ∈ leads (cutSupport S I)) (h : Separates J x) :
    3 ≤ finrank K (cutSupport S J) := by
  choose u hu hl using fun i => mem_leads.mp (hx i)
  let M : Matrix (Word n) (Fin 3) K :=
    Matrix.of (fun a i => u i (splice J a (x i)))
  have hm : M ∈ colBlock (cutSupport S J) := fun i => slice_mem_cutSupport hj (hu i) (x i)
  have he : (M.submatrix x id).det ≠ 0 := by
    rw [Matrix.det_apply',Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · simpa [M] using (Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => (hl i).1))
    · intro σ _ hn
      suffices (∏ i, u i (splice J (x (σ i)) (x i))) = 0 by
        simp only [M,submatrix_apply,of_apply,id_eq,this,mul_zero]
      by_contra hprod
      have hle := fun i hi => (hl i).2 _ (Finset.prod_ne_zero_iff.mp hprod i hi)
      have eq := (sum_eq_sum_iff_of_le hle).mp (perm_weight J x σ).symm
      apply hn
      apply Equiv.Perm.ext
      intro i
      apply h
      intro j hj'
      have w := congrFun (wordWeight_injective (eq i (mem_univ i))) j
      simpa only [splice,ite_eq_left hj',Equiv.Perm.one_apply] using w.symm
    · simp
  have hle := (M.rank_submatrix_le x id).trans (rank_le_of_colBlock hm)
  rw [rank_of_det_ne_zero he,Fintype.card_fin] at hle
  exact hle

end Ordered

variable [Fintype ι] [dec : DecidableEq ι]

omit [Fintype ι] in
private theorem two_coords (x : Fin 3 → Word n) (h : Separates I x) :
    ∃ i ∈ I, ∃ j ∈ I, Separates ({i,j} : Finset ι) x := by
  obtain ⟨i,hi',hi⟩ : ∃ i ∈ I, x 0 i ≠ x 1 i := by
    by_contra! hn
    exact (by decide : (0 : Fin 3) ≠ 1) (h _ _ hn)
  suffices ∃ j ∈ I, (x 0 i ≠ x 2 i ∨ x 0 j ≠ x 2 j) ∧ (x 1 i ≠ x 2 i ∨ x 1 j ≠ x 2 j) by
    obtain ⟨j,hj',hj,hk⟩ := this
    refine ⟨i,hi',j,hj',fun a b hab => ?_⟩
    have h₁ := hab i (by simp)
    have h₂ := hab j (by simp)
    have t₁ (e : x 0 i = x 2 i) (e' : x 0 j = x 2 j) := hj.elim (· e) (· e')
    have t₂ (e : x 1 i = x 2 i) (e' : x 1 j = x 2 j) := hk.elim (· e) (· e')
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact (hi h₁).elim
      | exact (hi h₁.symm).elim
      | exact (t₁ h₁ h₂).elim
      | exact (t₂ h₁ h₂).elim
      | exact (t₁ h₁.symm h₂.symm).elim
      | exact (t₂ h₁.symm h₂.symm).elim
  by_cases ha : x 0 i = x 2 i
  · obtain ⟨j,hj',hj⟩ : ∃ j ∈ I, x 0 j ≠ x 2 j := by
      by_contra! hn
      exact (by decide : (0 : Fin 3) ≠ 2) (h _ _ hn)
    exact ⟨j,hj',.inr hj,.inl (fun e => hi (ha.trans e.symm))⟩
  · obtain ⟨j,hj',hj⟩ : ∃ j ∈ I, x 1 j ≠ x 2 j := by
      by_contra! hn
      exact (by decide : (1 : Fin 3) ≠ 2) (h _ _ hn)
    exact ⟨j,hj',.inl ha,.inr hj⟩

def SmallDeletion (S : Set (Arr n K)) (I : Finset ι) : Prop :=
  ∀ i ∈ I ∩ active S, finrank K (cutSupport S (I.erase i)) ≤ 2

theorem effective_card_le_two (hd : Detects S I) (hs : SmallDeletion S I) :
    (I ∩ active S).card ≤ 2 := by
  let lo : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have heq : dec = lo.toDecidableEq := Subsingleton.elim _ _
  subst dec
  let U := cutSupport S I
  have hm : Fintype.card (Fin 3) ≤ Fintype.card (↥(leads U)) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hd.support.trans (finrank_le_card_leads U)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hm
  let x : Fin 3 → Word n := fun a => (e a).val
  have inj : Function.Injective x := fun _ _ h => e.injective (Subtype.ext h)
  have sep : Separates I x := by
    intro a b h
    obtain ⟨u,hu,lu⟩ := mem_leads.mp (e a).property
    obtain ⟨v,hv,lv⟩ := mem_leads.mp (e b).property
    have eq : splice I (x a) (x b) = x b := by
      funext k
      by_cases hk : k ∈ I
      · simpa [splice,hk] using h k hk
      · simp [splice,hk]
    have eq' : splice I (x b) (x a) = x a := by
      funext k
      by_cases hk : k ∈ I
      · simpa [splice,hk] using (h k hk).symm
      · simp [splice,hk]
    apply inj
    apply wordWeight_injective
    apply le_antisymm
    · have t := cutSupport_const hu (x a) (x b)
      rw [eq] at t
      exact lu.2 _ (by rw [t]; exact lu.1)
    · have t := cutSupport_const hv (x b) (x a)
      rw [eq'] at t
      exact lv.2 _ (by rw [t]; exact lv.1)
  obtain ⟨i,hi,j,hj,hij⟩ := two_coords x sep
  have bound : I ∩ active S ⊆ {i,j} := by
    intro k hk
    by_contra hn
    have se : Separates (I.erase k) x := by
      intro a b he
      apply hij
      intro l hl
      have hli : l ∈ I := (mem_insert.mp hl).elim (fun e => e.symm ▸ hi) (fun e => (mem_singleton.mp e).symm ▸ hj)
      exact he l (mem_erase.mpr ⟨fun eq => hn (eq ▸ hl),hli⟩)
    have t := three_le_support (erase_subset k I) x (fun a => (e a).property) se
    exact (by decide : ¬ (3:ℕ) ≤ 2) (t.trans (hs k hk))
  exact (card_le_card bound).trans (by simpa using (card_insert_le i {j}))


def SingleSide (S : Set (Arr n K)) (I : Finset ι) : Prop :=
  ∃ i, I ∩ active S = {i} ∧ legDim S i = finrank K (cutSupport S I) ∧ 3 ≤ legDim S i

def DoubleSide (S : Set (Arr n K)) (I : Finset ι) : Prop :=
  ∃ i j, i ≠ j ∧ I ∩ active S = {i,j} ∧ legDim S i = 2 ∧ legDim S j = 2

theorem side_choice (hd : Detects S I) (hs : SmallDeletion S I) :
    SingleSide S I ∨ DoubleSide S I := by
  have hc := effective_card_le_two hd hs
  have hr := hd.support
  rcases (show (I ∩ active S).card = 0 ∨ (I ∩ active S).card = 1 ∨
      (I ∩ active S).card = 2 by omega) with h|h|h
  · rw [cutSupport_active_eq,card_eq_zero.mp h] at hr
    have h0 := cutSupport_empty_le S
    omega
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    have he := cutSupport_active_eq S I
    rw [hi] at he
    exact .inl ⟨i,hi,he.symm,hr.trans he.le⟩
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp h
  have rank₂ (k l : ι) (nkl : k ≠ l) (hkl : I ∩ active S = {k,l}) :
      legDim S l = 2 := by
    have ht := hs k (by rw [hkl]; simp)
    have eh : I.erase k ∩ active S = {l} := by
      ext a
      simp only [mem_inter,mem_erase, and_assoc]
      rw [← mem_inter, hkl]
      by_cases h : a = k
      · subst a; simp [nkl]
      · simp [h]
    rw [cutSupport_active_eq,eh] at ht
    have hl : l ∈ active S := (mem_inter.mp (show l ∈ I ∩ active S by rw [hkl]; simp)).2
    exact le_antisymm ht (mem_filter.mp hl).2
  refine .inr ⟨i,j,ne,e,rank₂ j i ne.symm ?_,rank₂ i j ne e⟩
  rw [e,pair_comm]

theorem SingleSide.size (h : SingleSide S I) : (I ∩ active S).card = 1 := by
  obtain ⟨i,h,-⟩ := h
  rw [h,card_singleton]

theorem DoubleSide.size (h : DoubleSide S I) : (I ∩ active S).card = 2 := by
  obtain ⟨i,j,ne,e,-⟩ := h
  exact card_eq_two.mpr ⟨i,j,ne,e⟩

theorem SingleSide.dim (h : SingleSide S I) :
    finrank K (cutSupport S I) ≤ univ.sup n := by
  obtain ⟨i,_,he,_⟩ := h
  rw [← he]
  exact (legDim_le S i).trans (le_sup (mem_univ _))

theorem DoubleSide.dim (h : DoubleSide S I) : finrank K (cutSupport S I) ≤ 4 := by
  obtain ⟨i,j,ne,e,hi,hj⟩ := h
  rw [cutSupport_active_eq,e]
  apply (cutSupport_prod_le _ _).trans
  simp [ne,hi,hj]

theorem active_card (S : Set (Arr n K)) (I : Finset ι) :
    (active S).card = (I ∩ active S).card + (Iᶜ ∩ active S).card := by
  rw [← card_union_of_disjoint (show Disjoint (I ∩ active S) (Iᶜ ∩ active S) from
        Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right)]
  congr 1
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

end IrreducibleTensorCenters
