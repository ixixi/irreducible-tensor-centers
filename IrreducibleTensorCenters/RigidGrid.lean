module

public import IrreducibleTensorCenters.Upper
public import IrreducibleTensorCenters.LeadCount

/-! # A detecting cut with a full side, from eight leading words -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Finset Module CutWords
namespace RigidGrid

abbrev Bits := Bool × Bool

def board : Finset (Bits × Bits) :=
  univ.filter fun p => (p.1.1 && p.2.1) = false ∧ (p.1.2 && p.2.2) = false

theorem board_card : board.card = 9 := by decide

def flip (x : Bits) : Bits := (!x.1,!x.2)

theorem board_matching (E : Finset (Bits × Bits)) (he : E ⊆ board) (hc : 8 ≤ E.card) :
    (∃ m : Fin 3 ↪ Bits, ∀ i, (m i, flip (m i)) ∈ E) ∧
    (E.image Prod.fst = univ ∨ E.image Prod.snd = univ) := by
  have h : (board \ E).card ≤ 1 := by rw [card_sdiff_of_subset he, board_card]; omega
  constructor
  · let F := univ.filter fun u => (u,flip u) ∈ E
    have h₁ : (univ \ F).card ≤ (board \ E).card := by
      apply card_le_card_of_injOn (fun u => (u,flip u))
      · intro u hu
        refine mem_sdiff.mpr ⟨?_,fun ha => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
        exact (by decide : ∀ u : Bits, (u,flip u) ∈ board) u
      · exact fun _ _ _ _ e => congrArg Prod.fst e
    rw [card_sdiff_of_subset (subset_univ _),card_univ,show Fintype.card Bits = 4 by decide] at h₁
    obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := F)
      (by rw [Fintype.card_fin,Fintype.card_coe]; omega)
    exact ⟨m.trans (Function.Embedding.subtype _), fun i => (mem_filter.mp (m i).property).2⟩
  · by_contra! bad
    obtain ⟨u,hu⟩ := not_forall.mp (mt eq_univ_of_forall bad.1)
    obtain ⟨v,hv⟩ := not_forall.mp (mt eq_univ_of_forall bad.2)
    let o : Bits := (false,false)
    have hu' : (u,o) ∈ board \ E := mem_sdiff.mpr
      ⟨by simp [board,o],fun t => hu (mem_image_of_mem _ t)⟩
    have hv' : (o,v) ∈ board \ E := mem_sdiff.mpr
      ⟨by simp [board,o],fun t => hv (mem_image_of_mem _ t)⟩
    have eq := card_le_one.mp h _ hu' _ hv'
    have e : u = o := congrArg Prod.fst eq
    have hu'' : (u,(true,false)) ∈ board \ E := mem_sdiff.mpr
      ⟨by simp [board,e,o],fun t => hu (mem_image_of_mem _ t)⟩
    exact (by decide : (false,false) ≠ (true,false)) (congrArg Prod.snd (card_le_one.mp h _ hu' _ hu''))

variable {ι K : Type} [Field K] [Fintype ι] {n : ι → ℕ} {S : Set (Arr n K)}
section Ordered
variable [LinearOrder ι] {I : Finset ι}

theorem proj_card (S : Set (Arr n K)) (I : Finset ι) (b : Word n) :
    ((leads (diffSpan K S)).image (fun x => splice I x b)).card ≤
      finrank K (cutSupport S I) := by
  obtain ⟨m,_,hm⟩ := univ.exists_min_image wordWeight ⟨b,mem_univ _⟩
  rw [← card_leads]
  apply card_le_card_of_injOn (fun x => splice I x m)
  · intro _ hx; obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,h⟩ := mem_leads.mp hx'
    change splice I (splice I x b) m ∈ leads (cutSupport S I)
    rw [show splice I (splice I x b) m = splice I x m from by
      funext i; by_cases t : i ∈ I <;> simp [splice,t]]
    refine mem_leads.mpr ⟨_,slice_support hu I x,?_,?_⟩
    · rw [slice_apply,show splice I (splice I x m) x = x from by
        funext i;by_cases t : i ∈ I <;> simp [splice,t]]
      exact h.1
    intro y hy
    have he : wordWeight (splice I x m) + (wordWeight (splice I y x) + wordWeight (splice I m y)) =
        wordWeight y + (wordWeight x + wordWeight m) := by
      apply ofLex.injective
      funext i
      by_cases t : i ∈ I <;> simp only [wordWeight,ofLex_add,Pi.add_apply,ofLex_toLex,splice] <;> simp [t] <;> omega
    exact le_of_add_le_add_right ((add_le_add_right (add_le_add (h.2 _ hy) (hm _ (mem_univ _))) _).trans he.le)
  · intro _ hx _ hy e; obtain ⟨x,_,rfl⟩ := mem_image.mp hx; obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    funext i
    by_cases t : i ∈ I
    · simpa [splice,t] using congrFun e i
    · simp [splice,t]

theorem bit_code (S : Set (Arr n K)) (I : Finset ι) (b : Word n)
    (h : finrank K (cutSupport S I) ≤ 2) :
    ∃ c : Word n → Bool, ∀ x ∈ leads (diffSpan K S), ∀ y ∈ leads (diffSpan K S),
      c x = c y ↔ ∀ i ∈ I, x i = y i := by
  let E := (leads (diffSpan K S)).image (fun x => splice I x b)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := E) (β := Bool)
    (by rw [Fintype.card_coe,Fintype.card_bool];exact (proj_card S I b).trans h)
  let c := fun x : Word n => if t : splice I x b ∈ E then e ⟨_,t⟩ else false
  refine ⟨c,fun x hx y hy => ?_⟩
  have h1 : splice I x b ∈ E := mem_image_of_mem (fun x => splice I x b) hx
  have h2 : splice I y b ∈ E := mem_image_of_mem (fun x => splice I x b) hy
  simp only [c,dite_eq_left h1,dite_eq_left h2,e.injective.eq_iff,Subtype.mk.injEq]
  exact ⟨fun he i hi => by simpa [splice,hi] using congrFun he i,fun he => by
    funext i;by_cases t : i ∈ I
    · simp [splice,t,he i t]
    · simp [splice,t]⟩

theorem side_code (g : Grid S I) (b : Word n) (h : finrank K (cutSupport S I) = 3)
    (hi : legDim S g.i = 2) :
    ∃ f t : Word n → Bool, ∀ x ∈ leads (diffSpan K S), (f x && t x) = false ∧
      ∀ y ∈ leads (diffSpan K S),
        (f x = f y ↔ x g.i = y g.i) ∧
        (t x = t y ↔ ∀ j ∈ I, j ≠ g.i → x j = y j) := by
  obtain ⟨f,hf⟩ := bit_code S {g.i} b hi.le
  obtain ⟨t,ht⟩ := bit_code S (I.erase g.i) b g.rest.le
  let E := leads (diffSpan K S)
  have ei := (mem_inter.mp g.hi).1
  have hs : (E.image (fun x => (f x,t x))).card ≤ 3 := by
    refine le_trans ?_ ((proj_card S I b).trans h.le)
    apply card_le_card_of_surjOn (fun x => if z : ∃ y ∈ E, splice I y b = x then
      (f z.choose,t z.choose) else (false,false))
    intro _ hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    have hz : ∃ y ∈ E, splice I y b = splice I x b := ⟨x,hx',rfl⟩
    refine ⟨_,mem_image_of_mem (fun x => splice I x b) hx',?_⟩
    simp only [dite_eq_left hz]
    have he (j) (hj : j ∈ I) : hz.choose j = x j := by
      simpa [splice,hj] using congrFun hz.choose_spec.2 j
    exact Prod.ext ((hf _ hz.choose_spec.1 _ hx').mpr (by simpa using he _ ei))
      ((ht _ hz.choose_spec.1 _ hx').mpr (fun j hj => he j (mem_erase.mp hj).2))
  obtain ⟨⟨u,v⟩,-,hm⟩ := exists_mem_notMem_of_card_lt_card
    (hs.trans_lt (by decide : 3 < (univ : Finset Bits).card))
  refine ⟨fun x => f x == u,fun x => t x == v, fun x hx => ⟨?_,?_⟩⟩
  · have e : (f x,t x) ≠ (u,v) := fun he => hm (mem_image.mpr ⟨x,hx,he⟩)
    simp only [Bool.and_eq_false_imp,beq_iff_eq]
    grind
  intro y hy
  have eb : ∀ u a b : Bool, (a == u) = (b == u) ↔ a = b := by decide
  simp only [eb,hf x hx y hy,ht x hx y hy,mem_singleton,forall_eq,mem_erase,and_imp]
  exact ⟨trivial,⟨fun h j hj he => h j he hj, fun h j he hj => h j hj he⟩⟩

theorem dim_image (f : Word n → Bits) (I : Finset ι) (b : Word n)
    (hf : ∀ x ∈ leads (diffSpan K S), ∀ y ∈ leads (diffSpan K S),
      (∀ i ∈ I, x i = y i) → f x = f y)
    (h : (leads (diffSpan K S)).image f = univ) :
    4 ≤ finrank K (cutSupport S I) := by
  rw [← show (univ : Finset Bits).card = 4 by decide, ← h]
  refine le_trans ?_ (proj_card S I b)
  apply card_le_card_of_surjOn (fun x => if z : ∃ y ∈ leads (diffSpan K S), splice I y b = x then
      f z.choose else (false,false))
  intro _ hx
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  have hz : ∃ y ∈ leads (diffSpan K S), splice I y b = splice I x b := ⟨x,hx',rfl⟩
  refine ⟨_,mem_image_of_mem (fun x => splice I x b) hx',?_⟩
  simp only [dite_eq_left hz]
  exact hf _ hz.choose_spec.1 _ hx' fun j hj => by
    simpa [splice,hj] using congrFun hz.choose_spec.2 j


theorem selected_size (g : Grid S I) (d : DoubleSide S I) : legDim S g.i = 2 := by
  obtain ⟨i,j,_,e,hi,hj⟩ := d
  have t := g.hi
  rw [e,mem_insert,mem_singleton] at t
  rcases t with t|t <;> rw [t] <;> assumption

theorem cross_grid_detect (h : 8 ≤ finrank K (diffSpan K S))
    (l : DoubleSide S I) (r : DoubleSide S Iᶜ)
    (el : finrank K (cutSupport S I) = 3) (er : finrank K (cutSupport S Iᶜ) = 3) :
    ∃ J, Detects S J ∧ 4 ≤ finrank K (cutSupport S J) := by
  obtain ⟨g⟩ := l.grid
  obtain ⟨k⟩ := r.grid
  let E := leads (diffSpan K S)
  have hE : 8 ≤ E.card := h.trans (finrank_le_card_leads _)
  obtain ⟨b,-⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨f,t,hf⟩ := side_code g b el (selected_size g l)
  obtain ⟨u,v,hu⟩ := side_code k b er (selected_size k r)
  let z (x : Word n) := ((f x,u x),(t x,v x))
  let J : Finset ι := {g.i,k.i}
  have ig := (mem_inter.mp g.hi).1
  have ik := mem_compl.mp (mem_inter.mp k.hi).1
  have hz : E.image z ⊆ board := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(hf x hx).1,(hu x hx).1⟩
  have hinj : Set.InjOn z E := by
    intro x hx y hy he
    have ⟨h₁,h₂⟩ := (hf x hx).2 y hy
    have ⟨h₃,h₄⟩ := (hu x hx).2 y hy
    simp only [z,Prod.mk.injEq,h₁,h₂,h₃,h₄] at he
    funext i
    by_cases hi : i ∈ I
    · by_cases e : i = g.i
      · rw [e]; exact he.1.1
      exact he.2.1 i hi e
    · by_cases e : i = k.i
      · rw [e]; exact he.1.2
      exact he.2.2 i (mem_compl.mpr hi) e
  have hrow (x) (hx : x ∈ E) (y) (hy : y ∈ E) (e : ∀ i ∈ J, x i = y i) :
      (z x).1 = (z y).1 :=
    Prod.ext (((hf x hx).2 y hy).1.mpr (e _ (by simp [J])))
      (((hu x hx).2 y hy).1.mpr (e _ (by simp [J])))
  have hcol (x) (hx : x ∈ E) (y) (hy : y ∈ E) (e : ∀ i ∈ Jᶜ, x i = y i) :
      (z x).2 = (z y).2 := by
    apply Prod.ext
    · apply ((hf x hx).2 y hy).2.mpr
      intro i hi hi'
      exact e i (by simp [J,hi',show i ≠ k.i by rintro rfl; contradiction])
    · apply ((hu x hx).2 y hy).2.mpr
      intro i hi hi'
      exact e i (by simp [J,hi',show i ≠ g.i by rintro rfl; exact mem_compl.mp hi ig])
  obtain ⟨⟨m,hm⟩,hr⟩ := board_matching _ hz (hE.trans (card_image_of_injOn hinj).ge)
  choose x hx he using fun i => mem_image.mp (hm i)
  have hd : Detects S J := by
    by_contra hn
    simp only [Detects,not_exists,not_and,not_le] at hn
    apply noThree_leads_at _ J (fun w hw => show (flat J w).rank ≤ 2 from Nat.le_of_lt_succ (hn w hw)) x hx
    constructor
    · intro a c h
      have t := hrow _ (hx a) _ (hx c) h
      rw [he,he] at t
      exact m.injective t
    · intro a c h
      have t := hcol _ (hx a) _ (hx c) h
      rw [he,he] at t
      apply m.injective
      exact (by decide : ∀ a b : Bits, flip a = flip b → a = b) _ _ t
  rcases hr with hr|hr
  · exact ⟨J,hd,dim_image _ J b hrow ((image_image ..).symm.trans hr)⟩
  · exact ⟨Jᶜ,hd.compl,dim_image _ Jᶜ b hcol ((image_image ..).symm.trans hr)⟩

end Ordered
end RigidGrid

variable {ι K : Type} [Field K] [Fintype ι] [dec : DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}

theorem four_sides (h : Candidate S) (he : (active S).card = 4) (d : Detects S I) :
    DoubleSide S I ∧ DoubleSide S Iᶜ := by
  rw [active_card S I] at he
  rcases exceptional h.1 h.2.1 d h.2.2 with ⟨l,r,-⟩|⟨l,r⟩|⟨l,r⟩|hr
  all_goals first | exact hr | rw [l.size,r.size] at he; omega

/-- It is enough to start the quadratic argument with a cut whose first
projection is full, including when the original cut already had a center. -/
theorem full_side_center (h : Candidate S) (d : HighRank S) (he : (active S).card = 4)
    (hh : 8 ≤ finrank K (diffSpan K S)) :
    ∃ J D, Detects S J ∧ TensorCutCenter S J D ∧ finrank K (cutSupport S J) = 4 := by
  let lo : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have heq : dec = lo.toDecidableEq := Subsingleton.elim _ _
  subst dec
  obtain ⟨I,hd⟩ := d
  change Detects S I at hd
  obtain ⟨l,r⟩ := four_sides h he hd
  obtain ⟨J,hJ,h4⟩ : ∃ J, Detects S J ∧ 4 ≤ finrank K (cutSupport S J) := by
    by_cases h1 : 4 ≤ finrank K (cutSupport S I)
    · exact ⟨I,hd,h1⟩
    by_cases h2 : 4 ≤ finrank K (cutSupport S Iᶜ)
    · exact ⟨Iᶜ,hd.compl,h2⟩
    exact RigidGrid.cross_grid_detect hh l r (by have := hd.support;omega)
      (by have := hd.compl.support;omega)
  have hc : ∃ D, TensorCutCenter S J D := by
    by_contra hn
    have := (no_cut_case h.1 h.2.1 hJ hn).1
    omega
  obtain ⟨D,hD⟩ := hc
  exact ⟨J,D,hJ,hD,le_antisymm (four_sides h he hJ).1.dim h4⟩

end IrreducibleTensorCenters
