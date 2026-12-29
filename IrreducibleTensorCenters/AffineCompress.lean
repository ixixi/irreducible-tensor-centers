module

public import IrreducibleTensorCenters.Tensor

/-! # Compression of words along one axis

A matching after compression lifts by a row permutation. The choice of
permutation is allowed to depend on the matching. -/

@[expose] public section
namespace IrreducibleTensorCenters
namespace CutWords

open Function Finset

variable {ι : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι]

def Separates (I : Finset ι) (x : Fin 3 → Word n) : Prop :=
  ∀ a b, (∀ j ∈ I, x a j = x b j) → a = b

def NoThree (E : Finset (Word n)) : Prop :=
  ∀ (I : Finset ι) (x : Fin 3 → Word n), (∀ a, x a ∈ E) →
    Separates I x → Separates Iᶜ x → False

variable (E : Finset (Word n)) (i : ι) (l h : Fin (n i))

def shift (x : Word n) : Word n :=
  if x i = h ∧ update x i l ∉ E then update x i l else x

theorem shift_inj : Set.InjOn (shift E i l h) ↑E := by
  intro x hx y hy he
  change x ∈ E at hx
  change y ∈ E at hy
  unfold shift at he
  split at he <;> rename_i hx'
  · split at he <;> rename_i hy'
    · funext j
      by_cases hij : j = i
      · subst j; exact hx'.1.trans hy'.1.symm
      · simpa only [update_of_ne hij] using congrFun he j
    · exact (hx'.2 (he.symm ▸ hy)).elim
  · split at he <;> rename_i hy'
    · exact (hy'.2 (he ▸ hx)).elim
    · exact he

private theorem lift_matching (hl : l ≠ h) (I : Finset ι) (hi : i ∈ I)
    (x : Fin 3 → Word n) (hx : ∀ a, x a ∈ E.image (shift E i l h))
    (hr : Separates I x) (hc : Separates Iᶜ x) :
    ∃ y : Fin 3 → Word n, (∀ a, y a ∈ E) ∧ Separates I y ∧ Separates Iᶜ y := by
  classical
  have new (a : Fin 3) (ha : x a ∉ E) :
      x a i = l ∧ update (x a) i h ∈ E := by
    obtain ⟨z, hz, e⟩ := mem_image.mp (hx a)
    unfold shift at e
    split at e <;> rename_i h'
    · rw [← e, update_self, update_idem, ← h'.1, update_eq_self]
      exact ⟨rfl,hz⟩
    · exact (ha (e ▸ hz)).elim
  have high (a : Fin 3) (ha : x a i = h) : update (x a) i l ∈ E := by
    obtain ⟨z, hz, e⟩ := mem_image.mp (hx a)
    unfold shift at e
    split at e <;> rename_i h'
    · rw [← e, update_self] at ha; contradiction
    · rw [e] at h'
      exact by_contra (fun he => h' ⟨ha,he⟩)
  let R (a b : Fin 3) := ∀ j ∈ I, j ≠ i → x a j = x b j
  let move (a : Fin 3) := ∃ b, R a b ∧ x b ∉ E
  let p (a : Fin 3) : Equiv.Perm (Fin (n i)) := if move a then Equiv.swap l h else 1
  let y (a : Fin 3) := update (x a) i (p a (x a i))
  have off (a : Fin 3) (j : ι) (hj : j ≠ i) : y a j = x a j := update_of_ne hj _ _
  refine ⟨y, ?_, ?_, ?_⟩
  · intro a
    by_cases hn : x a ∉ E
    · have hm : move a := ⟨a, fun _ _ _ => rfl, hn⟩
      simpa only [y, p, ite_eq_left hm, (new a hn).1, Equiv.swap_apply_left] using
        (show update (x a) i h ∈ E from (new a hn).2)
    push Not at hn
    by_cases hm : move a
    · have ne : x a i ≠ l := by
        intro e
        obtain ⟨b,hab,hb⟩ := hm
        have eq := hr a b (fun j hj => by
          by_cases ji : j = i
          · subst j; exact e.trans (new b hb).1.symm
          · exact hab j hj ji)
        exact hb (eq ▸ hn)
      by_cases hh : x a i = h
      · simpa only [y, p, ite_eq_left hm, hh, Equiv.swap_apply_right] using high a hh
      · simpa only [y, p, ite_eq_left hm, Equiv.swap_apply_of_ne_of_ne ne hh, update_eq_self]
          using hn
    · simpa [y, p, hm] using hn
  · intro a b e
    have hab : R a b := fun j hj hji =>
      (off a j hji).symm.trans ((e j hj).trans (off b j hji))
    have hm : move a ↔ move b := by
      constructor
      · rintro ⟨c,hc',hc''⟩
        exact ⟨c, fun j hj ne => (hab j hj ne).symm.trans (hc' j hj ne), hc''⟩
      · rintro ⟨c,hc',hc''⟩
        exact ⟨c, fun j hj ne => (hab j hj ne).trans (hc' j hj ne), hc''⟩
    have ep : p a = p b := by simp only [p, hm]
    apply hr
    intro j hj
    by_cases hji : j = i
    · subst j
      apply (p b).injective
      simpa only [y, update_self, ep] using e i hi
    · exact hab j hj hji
  · intro a b e
    apply hc
    intro j hj
    have hji : j ≠ i := fun t => (mem_compl.mp hj) (t.symm ▸ hi)
    exact (off a j hji).symm.trans ((e j hj).trans (off b j hji))

theorem NoThree.shifted (hl : l ≠ h) (he : NoThree E) :
    NoThree (E.image (shift E i l h)) := by
  intro I x hx hr hc
  by_cases hi : i ∈ I
  · obtain ⟨y,hy,hr',hc'⟩ := lift_matching E i l h hl I hi x hx hr hc
    exact he I y hy hr' hc'
  · obtain ⟨y,hy,hr',hc'⟩ := lift_matching E i l h hl Iᶜ (mem_compl.mpr hi) x hx hc
      (by simpa using hr)
    exact he Iᶜ y hy hr' hc'

/-- A minimal family under coordinate compression. -/
def Lower (E : Finset (Word n)) : Prop :=
  ∀ x ∈ E, ∀ i, ∀ l : Fin (n i), l < x i → update x i l ∈ E

theorem compress (he : NoThree E) :
    ∃ F : Finset (Word n), F.card = E.card ∧ NoThree F ∧ Lower F := by
  classical
  let w (x : Word n) := ∑ j, (x j).val
  let Q := univ.filter (fun F : Finset (Word n) => F.card = E.card ∧ NoThree F)
  have hq : Q.Nonempty := ⟨E, by simp [Q,he]⟩
  obtain ⟨F,hf,hmin⟩ := Q.exists_min_image (fun F => ∑ x ∈ F, w x) hq
  obtain ⟨hcard,hn⟩ := (mem_filter.mp hf).2
  refine ⟨F,hcard,hn,?_⟩
  intro x hx k b hb
  by_contra hu
  let f := shift F k b (x k)
  have inj : Set.InjOn f ↑F := shift_inj _ _ _ _
  have hq' : F.image f ∈ Q :=
    mem_filter.mpr ⟨mem_univ _, (card_image_of_injOn inj).trans hcard,
      NoThree.shifted _ _ _ _ hb.ne hn⟩
  have le := hmin _ hq'
  rw [sum_image inj] at le
  apply (not_lt_of_ge le)
  apply sum_lt_sum
  · intro y _
    unfold f shift
    split <;> rename_i hc
    · apply sum_le_sum
      intro j _
      by_cases e : j = k
      · subst j
        rw [update_self, hc.1]
        exact hb.le
      · simp [update_of_ne e]
    · exact le_rfl
  · refine ⟨x,hx,?_⟩
    unfold f shift
    rw [ite_eq_left ⟨rfl,hu⟩]
    apply sum_lt_sum
    · intro j _
      by_cases e : j = k
      · subst j; rw [update_self]; exact hb.le
      · simp [update_of_ne e]
    · exact ⟨k, mem_univ _, by rw [update_self]; exact hb⟩

end CutWords
end IrreducibleTensorCenters
