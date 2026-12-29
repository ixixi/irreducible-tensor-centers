module

public import IrreducibleTensorCenters.LowSharp

/-! # Undoing a coordinate compression of a large family of words -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.CutWords
open Finset Function
variable {ι : Type} {n : ι → ℕ} [Fintype ι] [DecidableEq ι]
variable {E : Finset (Word n)}

private theorem unshift (hn : NoThree E) (hh : 2 * univ.sup n < E.card)
    (i : ι) (l h : Fin (n i)) (c : Word n)
    (hc : ∀ x ∈ E.image (shift E i l h), Near c x) : ∃ b, ∀ x ∈ E, Near b x := by
  classical
  let f := shift E i l h
  have near (x) (hx : x ∈ E) : Near c (f x) := hc _ (mem_image_of_mem _ hx)
  have off (x) {j} (hj : j ≠ i) : f x j = x j := by
    unfold f shift; split <;> simp [hj]
  let outer (x : Word n) := ∃ j, j ≠ i ∧ x j ≠ c j
  have axis {x} (hx : x ∈ E) {j} (ji : j ≠ i) (xj : x j ≠ c j)
      (a) (ai : a ≠ i) (aj : a ≠ j) : x a = c a :=
    by_contra fun e => aj (near x hx a j (by rwa [off _ ai]) (by rwa [off _ ji]))
  have fi {x} (hx : x ∈ E) (ho : outer x) : f x i = c i := by
    obtain ⟨j,ji,xj⟩ := ho
    exact by_contra fun e => ji (near x hx j i (by rwa [off _ ji]) e)
  have uniq {x y} (hx : x ∈ E) (hy : y ∈ E) (ho : outer x) (hp : outer y)
      (e : ∀ a, a ≠ i → x a = y a) : x = y := by
    apply shift_inj E i l h hx hy
    change f x = f y
    funext a
    by_cases ai : a = i
    · subst a; rw [fi hx ho,fi hy hp]
    · rw [off _ ai,off _ ai,e a ai]
  by_cases good : ∃ b : Fin (n i), ∀ x ∈ E, outer x → x i = b
  · obtain ⟨b,hb⟩ := good
    refine ⟨update c i b,?_⟩
    intro x hx j k hj hk
    by_cases ji : j = i
    · subst j
      by_cases ki : k = i
      · exact ki.symm
      · exact (hj (by simp [hb x hx ⟨k,ki,by simpa [ki] using hk⟩])).elim
    have xj : x j ≠ c j := by simpa [ji] using hj
    by_cases ki : k = i
    · subst k
      exact (hk (by simp [hb x hx ⟨j,ji,xj⟩])).elim
    exact near x hx j k (by rwa [off _ ji]) (by rw [off _ ki]; simpa [ki] using hk)
  push Not at good
  obtain ⟨x,hx,ox,_⟩ := good (c i)
  obtain ⟨y,hy,oy,ne⟩ := good (x i)
  obtain ⟨j,ji,xj⟩ := ox
  obtain ⟨k,ki,yk⟩ := oy
  have diff : ∃ a, a ≠ i ∧ x a ≠ y a := by
    by_contra! e
    exact ne (congrFun (uniq hx hy ⟨j,ji,xj⟩ ⟨k,ki,yk⟩ e).symm i)
  obtain ⟨a,ai,ha⟩ := diff
  have zx (z) (hz : z ∈ E) (h0 : ¬outer z) : z i = x i ∨ z i = y i := by
    by_contra! e
    apply hn {i} ![x,y,z]
    · intro t; fin_cases t <;> assumption
    · exact sep ⟨i, by simp,ne.symm⟩ ⟨i,by simp,e.1.symm⟩ ⟨i,by simp,e.2.symm⟩
    · exact sep ⟨a,by simp [ai],ha⟩
        ⟨j,by simp [ji],fun e => h0 ⟨j,ji,e ▸ xj⟩⟩
        ⟨k,by simp [ki],fun e => h0 ⟨k,ki,e ▸ yk⟩⟩
  have rest (z) (hz : z ∈ E) (r) (ri : r ≠ i) (rj : r ≠ j) (rk : r ≠ k) :
      z r = c r := by
    by_contra hr
    have ar : a ≠ r := by
      intro h
      subst a
      exact ha ((axis hx ji xj r ri rj).trans (axis hy ki yk r ri rk).symm)
    apply hn {i,r} ![x,y,z]
    · intro t; fin_cases t <;> assumption
    · exact sep ⟨i,by simp,ne.symm⟩
        ⟨r,by simp,fun e => hr (e.symm.trans (axis hx ji xj r ri rj))⟩
        ⟨r,by simp,fun e => hr (e.symm.trans (axis hy ki yk r ri rk))⟩
    · exact sep ⟨a,by simp [ai,ar],ha⟩
        ⟨j,by simp [ji,rj.symm],fun e => xj (e.trans (axis hz ri hr j ji rj.symm))⟩
        ⟨k,by simp [ki,rk.symm],fun e => yk (e.trans (axis hz ri hr k ki rk.symm))⟩
  let code (z : ↥E) : Fin (n j) ⊕ Fin (n k) :=
    if z.val j ≠ c j then .inl (z.val j) else
    if z.val k ≠ c k then .inr (z.val k) else
    if z.val i = x i then .inl (c j) else .inr (c k)
  have same (u v : ↥E) (r) (ri : r ≠ i) (ur : u.val r ≠ c r)
      (e : u.val r = v.val r) : u = v := by
    have vr : v.val r ≠ c r := e ▸ ur
    apply Subtype.ext
    apply uniq u.property v.property ⟨r,ri,ur⟩ ⟨r,ri,vr⟩
    intro t ti
    by_cases tr : t = r
    · subst t; exact e
    exact (axis u.property ri ur _ ti tr).trans (axis v.property ri vr _ ti tr).symm
  have none (u : ↥E) (uj : ¬u.val j ≠ c j) (uk : ¬u.val k ≠ c k) :
      ¬outer u.val := by
    rintro ⟨r,ri,hr⟩
    exact hr (rest _ u.property r ri (by rintro rfl; contradiction) (by rintro rfl; contradiction))
  have inj : Injective code := by
    intro u v he
    have inner (ou : ¬outer u.val) (ov : ¬outer v.val) (ei : u.val i = v.val i) : u = v := by
      apply Subtype.ext
      funext r
      by_cases ri : r = i
      · subst r; exact ei
      exact (show u.val r = c r from by_contra fun e => ou ⟨r,ri,e⟩).trans
        (show v.val r = c r from by_contra fun e => ov ⟨r,ri,e⟩).symm
    unfold code at he
    split_ifs at he <;> simp only [Sum.inl.injEq,Sum.inr.injEq] at he
    all_goals first
      | contradiction
      | exact same u v j ji (by assumption) he
      | exact same u v k ki (by assumption) he
      | exact (Ne.symm (by assumption) he).elim
      | exact inner (none u (by assumption) (by assumption)) (none v (by assumption) (by assumption))
          (Eq.trans (by assumption : u.val i = x i) (Eq.symm (by assumption : v.val i = x i)))
      | exact inner (none u (by assumption) (by assumption)) (none v (by assumption) (by assumption))
          (((zx _ u.property (none u (by assumption) (by assumption))).resolve_left (by assumption)).trans
            ((zx _ v.property (none v (by assumption) (by assumption))).resolve_left (by assumption)).symm)
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_sum,Fintype.card_fin] at le
  have : n j ≤ univ.sup n := le_sup (mem_univ j)
  have : n k ≤ univ.sup n := le_sup (mem_univ k)
  omega

theorem large_near [∀ i, NeZero (n i)] (he : NoThree E)
    (hh : max (2 * univ.sup n) 8 < E.card) : ∃ c, ∀ x ∈ E, Near c x := by
  by_contra hE
  classical
  let w (x : Word n) := ∑ j, (x j).val
  let Q := univ.filter (fun F : Finset (Word n) => F.card = E.card ∧ NoThree F ∧ ¬ ∃ c, ∀ x ∈ F, Near c x)
  have hq : Q.Nonempty := ⟨E, mem_filter.mpr ⟨mem_univ _,rfl,he,hE⟩⟩
  obtain ⟨F,hf,hmin⟩ := Q.exists_min_image (fun F => ∑ x ∈ F, w x) hq
  obtain ⟨hcard,hn,hnc⟩ := (mem_filter.mp hf).2
  rw [← hcard] at hh
  apply hnc
  refine ⟨0,lower_near ?_ hn hh⟩
  intro x hx k b hb
  by_contra hu
  let f := shift F k b (x k)
  have inj : Set.InjOn f ↑F := shift_inj _ _ _ _
  have hq' : F.image f ∈ Q :=
    mem_filter.mpr ⟨mem_univ _, (card_image_of_injOn inj).trans hcard,
      NoThree.shifted _ _ _ _ hb.ne hn,fun ⟨c,hc⟩ =>
        hnc (unshift hn (lt_of_le_of_lt (le_max_left _ _) hh) k b (x k) c hc)⟩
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

end IrreducibleTensorCenters.CutWords
