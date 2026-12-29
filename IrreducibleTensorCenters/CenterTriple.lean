module

public import IrreducibleTensorCenters.Exception
public import IrreducibleTensorCenters.Preliminaries

/-! # Selecting three points simultaneously on all cuts -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset
variable {ι K σ A : Type} [Field K]

/-- The predicate holds on a nonempty principal open. For an irreducible
family this gives a dense open, including when the family is not closed. -/
def Generally (coord : A → σ → K) (S : Set A) (P : A → Prop) : Prop :=
  ∃ f, PolyFn coord f ∧ (∃ x ∈ S, f x ≠ 0) ∧ ∀ x ∈ S, f x ≠ 0 → P x

section General
variable {coord : A → σ → K} {S : Set A} {P Q : A → Prop}

theorem Generally.witness (h : Generally coord S P) : ∃ x ∈ S, P x := by
  obtain ⟨_,_,⟨x,hx,h⟩,t⟩ := h
  exact ⟨x,hx,t x hx h⟩

theorem Generally.imp (h : Generally coord S P) (g : ∀ x ∈ S, P x → Q x) :
    Generally coord S Q := by
  obtain ⟨f,hf,hw,t⟩ := h
  exact ⟨f,hf,hw,fun x hx he => g x hx (t x hx he)⟩

theorem Generally.and (hi : Irred coord S) (p : Generally coord S P) (q : Generally coord S Q) :
    Generally coord S (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,hw,t⟩ := p
  obtain ⟨g,hg,hv,u⟩ := q
  obtain ⟨x,hx,a,b⟩ := hi.meet hf hg hw hv
  exact ⟨_,hf.mul hg,⟨x,hx,mul_ne_zero a b⟩,fun x hx h =>
    ⟨t x hx (left_ne_zero_of_mul h),u x hx (right_ne_zero_of_mul h)⟩⟩

theorem Irred.generally_all {τ : Type} (hi : Irred coord S) (B : Finset τ)
    (P : τ → A → Prop) (h : ∀ i ∈ B, Generally coord S (P i)) :
    Generally coord S (fun x => ∀ i ∈ B, P i x) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hi.nonempty
    exact ⟨_,.const 1,⟨x,hx,one_ne_zero⟩,fun _ _ _ i hi => (notMem_empty i hi).elim⟩
  | @insert i B hi' ih =>
    simp only [forall_mem_insert]
    exact Generally.and hi (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Irred.generally_rank {m n : Type} [Fintype m] [Fintype n]
    (_hi : Irred coord S) {M : A → Matrix m n K} (p : PolyMat coord M) {k : ℕ}
    (h : ∃ x ∈ S, k < (M x).rank) : Generally coord S (fun x => k < (M x).rank) := by
  simp only [← not_le,rank_le_iff_minors,not_forall] at h
  obtain ⟨x,hx,i,j,hw⟩ := h
  exact ⟨_,p.minor i j,⟨x,hx,hw⟩,fun y _ hy => lt_of_not_ge fun e =>
    hy ((rank_le_iff_minors _ _).mp e i j)⟩

theorem Generally.dense (h : Generally coord S P) (hi : Irred coord S)
    {g : A → K} (hg : PolyFn coord g) (hw : ∃ x ∈ S, g x ≠ 0) :
    ∃ x ∈ S, P x ∧ g x ≠ 0 := by
  obtain ⟨_,hf,hf',hp⟩ := h
  obtain ⟨x,hx,hf'',hg'⟩ := hi.meet hf hg hf' hw
  exact ⟨x,hx,hp x hx hf'',hg'⟩

end General

variable [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {S : Set (Arr n K)} {D x y z : Arr n K} {I : Finset ι}

/-- A triple of independent column lines. -/
def FreeThree (I : Finset ι) (x y z : Arr n K) : Prop :=
  3 ≤ finrank K ↥(mCols (flat I x) ⊔ mCols (flat I y) ⊔ mCols (flat I z))

omit [Fintype ι] in
theorem residual_nonzero (D : Arr n K) (h : 1 ≤ finrank K (cutSupport S I)) :
    ∃ x ∈ S, x-D ≠ 0 := by
  by_contra! hh
  have e : cutSupport S I ≤ ⊥ := cutSupport_le_of_shift (D := D) (fun x hx => by
    rw [hh x hx,mCols_le]
    exact fun j => zero_mem _)
  rw [le_bot_iff.mp e,finrank_bot] at h
  omega

theorem exists_free_three (hd : IsCenter S D) (h : 3 ≤ finrank K (cutSupport S I)) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, FreeThree I (x-D) (y-D) (z-D) := by
  obtain ⟨x,hx,hn⟩ := residual_nonzero D (le_trans (by decide : 1 ≤ 3) h)
  obtain ⟨y,hy,ht⟩ := exists_independent D (le_trans (by decide : 2 ≤ 3) h) hn
  rw [rank_fromCols] at ht
  refine ⟨x,hx,y,hy,?_⟩
  by_contra! hh
  let U := mCols (flat I (x-D)) ⊔ mCols (flat I (y-D))
  have hs : finrank K U ≤ 2 := by
    have a := finrank_sup_add_finrank_inf_eq (mCols (flat I (x-D))) (mCols (flat I (y-D)))
    rw [finrank_mCols,finrank_mCols] at a
    have := hd x hx I
    have := hd y hy I
    unfold U
    omega
  have he : cutSupport S I ≤ U := by
    apply cutSupport_le_of_shift (D := D)
    intro z hz
    have q := hh z hz
    unfold FreeThree at q
    have t : U = U ⊔ mCols (flat I (z-D)) := eq_of_le_of_finrank_le le_sup_left (by
      unfold U
      omega)
    exact le_sup_right.trans t.ge
  exact (by decide : ¬ (3:ℕ) ≤ 2) (h.trans ((finrank_mono he).trans hs))

theorem three_cols_of_two_legs {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (xy : Disjoint (mCols (flat {i} x)) (mCols (flat {i} y)))
    (xz : Disjoint (mCols (flat {j} x)) (mCols (flat {j} z))) :
    Disjoint (mCols (flat I x)) (mCols (flat I y) ⊔ mCols (flat I z)) := by
  apply Submodule.disjoint_def.mpr
  intro u hu ht
  obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp ht
  have t : Disjoint (mCols (flat {j} u)) (mCols (flat {j} w)) := by
    exact xz.mono (mCols_le.mpr (slice_mem_cols (singleton_subset_iff.mpr hj) hu))
      (mCols_le.mpr (slice_mem_cols (singleton_subset_iff.mpr hj) hw))
  have a := mCols_sub_eq_of_disjoint (disjoint_singleton_left.mpr
    (show i ∉ ({j} : Finset ι) by simp [ne])) t
  rw [show u - w = v by rw [← e,add_sub_cancel_right]] at a
  have hc : mCols (flat {i} u) ≤ mCols (flat {i} y) :=
    (le_sup_left.trans a.ge).trans (mCols_le.mpr (slice_mem_cols (singleton_subset_iff.mpr hi) hv))
  have hc' : mCols (flat {i} u) ≤ mCols (flat {i} x) :=
    mCols_le.mpr (slice_mem_cols (singleton_subset_iff.mpr hi) hu)
  funext b
  have q := Submodule.disjoint_def.mp xy _ (hc' (col_mem_mCols _ b)) (hc (col_mem_mCols _ b))
  simpa [Matrix.col] using congrFun q b


abbrev Triple (n : ι → ℕ) (K : Type) := Arr n K × Arr n K × Arr n K

def tripleCoord (p : Triple n K) : (Word n ⊕ Word n ⊕ Word n) → K :=
  pairCoord id (pairCoord id id) p

def Spread (I : Finset ι) (x y : Arr n K) : Prop :=
  1 < ((flat I x).fromCols (flat I y)).rank

def Varied (S : Set (Arr n K)) (x y z : Arr n K) : Prop :=
  ∀ i ∈ active S, Spread {i} x y ∧ Spread {i} x z ∧ Spread {i} y z

def Wide (S : Set (Arr n K)) (I : Finset ι) : Prop :=
  2 ≤ (I ∩ active S).card ∨ 3 ≤ finrank K (cutSupport S I)

theorem IsCenter.generic_varied (_hd : IsCenter S D) (hi : Irred id S) :
    Generally tripleCoord (S ×ˢ S ×ˢ S) (fun p =>
      Varied S (p.1-D) (p.2.1-D) (p.2.2-D)) := by
  have ht : Irred tripleCoord (S ×ˢ S ×ˢ S) := hi.prod (hi.prod hi)
  apply ht.generally_all (active S) (fun i p =>
    Spread {i} (p.1-D) (p.2.1-D) ∧ Spread {i} (p.1-D) (p.2.2-D) ∧
      Spread {i} (p.2.1-D) (p.2.2-D))
  intro i h
  have hv : 2 ≤ finrank K (cutSupport S {i}) := (mem_filter.mp h).2
  obtain ⟨x,hx,nx⟩ := residual_nonzero D (le_trans (by decide : 1 ≤ 2) hv)
  obtain ⟨y,hy,hxy⟩ := exists_independent D hv nx
  have a : PolyMat tripleCoord (fun p : Triple n K => flat {i} (p.1-D)) :=
    fun r c => (PolyFn.var (coord := @tripleCoord ι K n) (.inl (splice {i} r c))).sub (.const _)
  have b : PolyMat tripleCoord (fun p : Triple n K => flat {i} (p.2.1-D)) :=
    fun r c => (PolyFn.var (coord := @tripleCoord ι K n) (.inr (.inl (splice {i} r c)))).sub (.const _)
  have c : PolyMat tripleCoord (fun p : Triple n K => flat {i} (p.2.2-D)) :=
    fun r c => (PolyFn.var (coord := @tripleCoord ι K n) (.inr (.inr (splice {i} r c)))).sub (.const _)
  have aug {F G : Triple n K → Matrix (Word n) (Word n) K}
      (f : PolyMat tripleCoord F) (g : PolyMat tripleCoord G) :
      PolyMat tripleCoord (fun p => (F p).fromCols (G p)) := by
    rintro r (j|j)
    · exact f r j
    · exact g r j
  exact Generally.and ht
    (ht.generally_rank (aug a b) (k := 1) ⟨(x,y,y),⟨hx,hy,hy⟩,hxy⟩)
    (Generally.and ht (ht.generally_rank (aug a c) (k := 1) ⟨(x,y,y),⟨hx,hy,hy⟩,hxy⟩)
      (ht.generally_rank (aug b c) (k := 1) ⟨(x,x,y),⟨hx,hx,hy⟩,hxy⟩))

theorem Varied.free (hv : Varied S x y z) (hx : IsSimple x) (hy : IsSimple y)
    (hz : IsSimple z) (h : 2 ≤ (I ∩ active S).card) : FreeThree I x y z := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp h
  obtain ⟨hi,ai⟩ := mem_inter.mp hi
  obtain ⟨hj,aj⟩ := mem_inter.mp hj
  have a := hv i ai
  have b := hv j aj
  have dab := disjoint_cols_of_aug (hx {i}) (hy {i}) a.1
  have dac := disjoint_cols_of_aug (hx {j}) (hz {j}) b.2.1
  have dbc := disjoint_cols_of_aug (hy {i}) (hz {i}) a.2.2
  have d1 := three_cols_of_two_legs hi hj ne dab dac
  have d2 := disjoint_cols_mono (singleton_subset_iff.mpr hi) dbc
  have hn : x ≠ 0 := by
    apply independent_ne (I := {i}) (hy _)
    rw [rank_fromCols,sup_comm,← rank_fromCols]
    exact a.1
  have px := rank_pos_flat I hn
  have py := rank_pos_flat I (independent_ne (hx _) a.1)
  have pz := rank_pos_flat I (independent_ne (hy _) a.2.2)
  have t := finrank_sup_add_finrank_inf_eq (mCols (flat I x))
      (mCols (flat I y) ⊔ mCols (flat I z))
  have q := finrank_sup_add_finrank_inf_eq (mCols (flat I y)) (mCols (flat I z))
  rw [disjoint_iff.mp d1,finrank_bot,finrank_mCols] at t
  rw [disjoint_iff.mp d2,finrank_bot,finrank_mCols,finrank_mCols] at q
  rw [FreeThree,sup_assoc]
  omega

theorem generic_triple (hd : IsCenter S D) (hi : Irred id S) :
    Generally tripleCoord (S ×ˢ S ×ˢ S) (fun p =>
      Varied S (p.1-D) (p.2.1-D) (p.2.2-D) ∧
      ∀ I, Wide S I → FreeThree I (p.1-D) (p.2.1-D) (p.2.2-D)) := by
  have ht : Irred tripleCoord (S ×ˢ S ×ˢ S) := hi.prod (hi.prod hi)
  refine Generally.and ht (hd.generic_varied hi) ?_
  suffices ∀ I : Finset ι, Wide S I → Generally tripleCoord (S ×ˢ S ×ˢ S)
      (fun p => FreeThree I (p.1-D) (p.2.1-D) (p.2.2-D)) by
    classical
    exact (ht.generally_all (univ.filter (Wide S)) (fun I p =>
      FreeThree I (p.1-D) (p.2.1-D) (p.2.2-D))
      (fun I h => this I (mem_filter.mp h).2)).imp (fun _ _ h I a => h I (by simpa))
  rintro I (h|h)
  · exact (hd.generic_varied hi).imp fun p hp a => a.free
      (hd _ hp.1) (hd _ hp.2.1) (hd _ hp.2.2) h
  let M (p : Triple n K) :=
    ((flat I (p.1-D)).fromCols (flat I (p.2.1-D))).fromCols (flat I (p.2.2-D))
  have pm : PolyMat tripleCoord M := by
    rintro a ((j|j)|j)
    · exact (PolyFn.var (coord := @tripleCoord ι K n) (.inl (splice I a j))).sub (.const _)
    · exact (PolyFn.var (coord := @tripleCoord ι K n) (.inr (.inl (splice I a j)))).sub (.const _)
    · exact (PolyFn.var (coord := @tripleCoord ι K n) (.inr (.inr (splice I a j)))).sub (.const _)
  obtain ⟨x,hx,y,hy,z,hz,f⟩ := exists_free_three hd h
  have e (p : Triple n K) : 2 < (M p).rank ↔ FreeThree I (p.1-D) (p.2.1-D) (p.2.2-D) := by
    unfold M
    rw [← finrank_mCols,mCols_fromCols,mCols_fromCols,FreeThree]
    rfl
  exact (ht.generally_rank pm (k := 2) ⟨(x,y,z),⟨hx,hy,hz⟩,(e _).mpr f⟩).imp
    (fun p _ => (e p).mp)

end IrreducibleTensorCenters

