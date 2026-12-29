module

public import IrreducibleTensorCenters.CenterLow
public import IrreducibleTensorCenters.Upper
public import IrreducibleTensorCenters.LowSpace
public import IrreducibleTensorCenters.RigidRank

/-! # Filling the block of the active factors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {D x : Arr n K} {i : ι}

/-- The whole block on the support subspaces of the individual legs. -/
def legBox (S : Set (Arr n K)) : Submodule K (Arr n K) where
  carrier := {x | ∀ i, mCols (flat {i} x) ≤ cutSupport S {i}}
  zero_mem' _ := mCols_le.mpr fun _ => zero_mem _
  add_mem' ha hb i := mCols_le.mpr fun j =>
    add_mem (mCols_le.mp (ha i) j) (mCols_le.mp (hb i) j)
  smul_mem' c _ ha i := mCols_le.mpr fun j =>
    (cutSupport S {i}).smul_mem c (mCols_le.mp (ha i) j)

omit [Fintype ι] in
theorem diffSpan_le_legBox (S : Set (Arr n K)) : diffSpan K S ≤ legBox S :=
  fun _ hx i => mCols_le.mpr (slice_support hx {i})

omit [Fintype ι] in
theorem legBox_support (S : Set (Arr n K)) (i : ι) :
    cutSupport (↑(legBox S)) {i} = cutSupport S {i} := by
  apply le_antisymm
  · rw [cutSupport_le,diffSpan_submodule]
    exact fun x hx b => mCols_le.mp (hx i) b
  · rw [cutSupport_le]
    intro x hx b
    exact slice_support (by rw [diffSpan_submodule]; exact diffSpan_le_legBox S hx) _ _

theorem legBox_bound (S : Set (Arr n K)) :
    finrank K (legBox S) ≤ ∏ i ∈ active S, legDim S i := by
  let U : Set (Arr n K) := ↑(legBox S)
  have leg (i) : legDim U i = legDim S i := by
    unfold legDim
    exact congrArg (fun P : Submodule K (Arr n K) => finrank K P) (legBox_support S i)
  have e : active U = active S := by
    unfold active
    simp_rw [leg]
  have u : cutSupport U univ = legBox S :=
    (cutSupport_univ U).trans (diffSpan_submodule _)
  rw [← u,cutSupport_active_eq,univ_inter,e]
  have bound := cutSupport_prod_le U (active S)
  simp_rw [leg] at bound
  exact bound

theorem residual_in_box (hd : Detects S I) (h : TensorCutCenter S I D) (hx : x ∈ S) :
    x-D ∈ legBox S := by
  intro i
  by_cases e : i ∈ I
  · exact residual_le_support hd h (singleton_subset_iff.mpr e) hx
  · exact residual_le_support hd.compl h.compl (singleton_subset_iff.mpr (mem_compl.mpr e)) hx

def ProductShape (S : Set (Arr n K)) (i : ι) : Prop :=
  3 ≤ univ.sup n ∧ legDim S i = univ.sup n ∧ DoubleSide S ({i} : Finset ι)ᶜ

theorem ProductShape.active_i (h : ProductShape S i) : i ∈ active S :=
  mem_filter.mpr ⟨mem_univ _,by rw [h.2.1]; exact (by decide : 2 ≤ 3).trans h.1⟩

theorem ProductShape.prod_dim (h : ProductShape S i) :
    ∏ a ∈ active S, legDim S a = 4 * univ.sup n := by
  obtain ⟨j,k,ne,e,hj,hk⟩ := h.2.2
  have b : ({i} : Finset ι)ᶜ ∩ active S = (active S).erase i := by ext a; simp
  rw [b] at e
  rw [← mul_prod_erase _ _ h.active_i,e,h.2.1]
  simp [ne,hj,hk,mul_comm]

theorem ProductShape.full (h : ProductShape S i) (hh : 4 * univ.sup n ≤ finrank K (diffSpan K S)) :
    diffSpan K S = legBox S := by
  apply eq_of_le_of_finrank_le (diffSpan_le_legBox S)
  exact (legBox_bound S).trans (h.prod_dim.le.trans hh)

theorem ProductShape.cut (h : ProductShape S i) (hi : Irred id S)
    (hc : IsCenter S D) : Detects S {i} := by
  classical
  have c : 1 ≤ (active S).card := card_pos.mpr ⟨i,h.active_i⟩
  have := hi.infinite_of_active c
  obtain ⟨a,hv⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have ⟨ha,hb⟩ : a ≠ 0 ∧ a ≠ 1 := by simpa using hv
  obtain ⟨p,hp,hp'⟩ := (three_point_detect hc hi ha hb).witness
  exact ⟨_,triDiff_mem a hp.1 hp.2.1 hp.2.2,
    (hp' {i} (.inr (show 3 ≤ legDim S i by rw [h.2.1];exact h.1)) (.inl h.2.2.size.ge)).ge⟩

/-- In the indicated format the split residuals are products of one
vector and a two-by-two matrix. At least one residual must be nonsimple. -/
def IsProductExtremal (S : Set (Arr n K)) : Prop :=
  ∃ i, ProductShape S i ∧ finrank K (diffSpan K S) = 4 * univ.sup n ∧
    ∃ D, TensorCutCenter S {i} D ∧ (∀ x ∈ S, x-D ∈ legBox S) ∧ ¬ IsCenter S D

theorem product_shape_of_sides (hl : SingleSide S I) (hr : DoubleSide S Iᶜ)
    (he : 4 * univ.sup n ≤ finrank K (diffSpan K S)) :
    finrank K (diffSpan K S) = 4 * univ.sup n ∧ finrank K (cutSupport S Iᶜ) = 4 ∧
    ∃ i ∈ I, ProductShape S i := by
  have le := diffSpan_dim_le S I
  have a := hl.dim
  have b := hr.dim
  have bound := Nat.mul_le_mul a b
  have e : finrank K (diffSpan K S) = 4 * univ.sup n :=
    le_antisymm (le.trans (bound.trans (Nat.mul_comm _ _).le)) he
  have el : finrank K (cutSupport S I) = univ.sup n := by
    have t := le.trans (Nat.mul_le_mul_left _ b)
    omega
  obtain ⟨i,ai,hi,li⟩ := hl
  have er : finrank K (cutSupport S Iᶜ) = 4 := by
    by_contra! q
    have t := le.trans (Nat.mul_le_mul a (show finrank K (cutSupport S Iᶜ) ≤ 3 by omega))
    omega
  have m : i ∈ I ∩ active S := by rw [ai];simp
  refine ⟨e,er,i,(mem_inter.mp m).1,by omega,hi.trans el,?_⟩
  have t : ({i} : Finset ι)ᶜ ∩ active S = Iᶜ ∩ active S := by
    ext k
    have eq := Finset.ext_iff.mp ai k
    simp only [mem_inter,mem_singleton,mem_compl] at eq ⊢
    tauto
  obtain ⟨j,k,ne,hj,hk⟩ := hr
  exact ⟨j,k,ne,t.trans hj,hk⟩

theorem product_forward (hc : Candidate S) (hd : Detects S I)
    (hl : SingleSide S I) (hr : DoubleSide S Iᶜ)
    (he : 4 * univ.sup n ≤ finrank K (diffSpan K S)) : IsProductExtremal S := by
  obtain ⟨eq,r,i,hi,p⟩ := product_shape_of_sides hl hr he
  obtain ⟨D,hD⟩ : ∃ D, TensorCutCenter S I D := by
    by_contra hn
    have t := (no_cut_case hc.1 hc.2.1 hd.compl (no_cut_compl hn)).1
    omega
  exact ⟨i,p,eq,D,fun _ hx => single_side_split hd hD hl hi hx,
    fun _ hx => residual_in_box hd hD hx,fun e => hc.2.2 ⟨D,e⟩⟩


theorem ProductShape.rank_bound (h : ProductShape S i)
    (hx : x ∈ diffSpan K S) (he : (flat {i} x).rank ≤ 2) (J : Finset ι) :
    (flat J x).rank ≤ 2 := by
  obtain ⟨j,k,_,e,hj,hk⟩ := h.2.2
  have f (t) (ht : t ∈ active S) : t = i ∨ t = j ∨ t = k := by
    by_cases ne : t = i
    · exact .inl ne
    have a : t ∈ ({i} : Finset ι)ᶜ ∩ active S := mem_inter.mpr ⟨by simpa,ht⟩
    simpa [ne,e] using a
  have g (A : Finset ι) (ha : i ∉ A) : (flat A x).rank ≤ 2 := by
    by_cases aj : j ∈ A
    · by_cases ak : k ∈ A
      · rw [← rank_transpose, ← flat_compl]
        rw [rank_agree (B := {i}) hx (by
          intro t ht
          rcases f t ht with e1|e1|e1 <;> subst t
          · simp [ha]
          · have : j ≠ i := by rintro rfl;exact ha aj
            simp [aj,this]
          · have : k ≠ i := by rintro rfl;exact ha ak
            simp [ak,this])]
        exact he
      exact rank_small_side hx j hj (fun t ht h => by
        rcases f t ht with e1|e1|e1 <;> subst t
        · exact (ha h).elim
        · rfl
        · exact (ak h).elim)
    exact rank_small_side hx k hk (fun t ht h => by
      rcases f t ht with e1|e1|e1 <;> subst t
      · exact (ha h).elim
      · exact (aj h).elim
      · rfl)
  by_cases e : i ∈ J
  · rw [← rank_transpose, ← flat_compl]
    exact g Jᶜ (by simpa)
  exact g J e

theorem ProductShape.witness (h : ProductShape S i) (hc : TensorCutCenter S {i} D)
    (hb : ∀ x ∈ S, x-D ∈ legBox S) :
    ¬ IsCenter S D ↔ ∃ x ∈ S, ∃ j ∈ ({i} : Finset ι)ᶜ ∩ active S,
      (flat {j} (x-D)).rank = 2 := by
  constructor
  · intro hn
    obtain ⟨x,hx,j,r⟩ : ∃ x ∈ S, ∃ j, 2 ≤ (flat {j} (x-D)).rank := by
      by_contra! e
      exact hn fun x hx => simple_of_legs fun j => Nat.le_of_lt_succ (e x hx j)
    have ne : j ≠ i := by rintro rfl;have := hc x hx;omega
    have le : (flat {j} (x-D)).rank ≤ legDim S j := by
      rw [← finrank_mCols]
      exact finrank_mono (hb x hx j)
    have aj : j ∈ ({i} : Finset ι)ᶜ ∩ active S :=
      mem_inter.mpr ⟨by simpa,mem_filter.mpr ⟨mem_univ _,r.trans le⟩⟩
    refine ⟨x,hx,j,aj,le_antisymm (le.trans ?_) r⟩
    obtain ⟨a,b,_,e,ha,hb⟩ := h.2.2
    rw [e,mem_insert,mem_singleton] at aj
    rcases aj with rfl|rfl
    · exact ha.le
    · exact hb.le
  · rintro ⟨x,hx,j,_,he⟩ hz
    have := hz _ hx {j}
    omega

theorem product_converse (hi : Irred id S) (h : IsProductExtremal S) : Candidate S := by
  obtain ⟨i,p,_,D,hD,_,hn⟩ := h
  refine ⟨hi,?_,?_⟩
  · intro x hx y hy J
    refine p.rank_bound (sub_mem_diffSpan K hx hy) ?_ J
    rw [← sub_sub_sub_cancel_right x y D, flat_sub]
    rw [← finrank_mCols]
    apply (finrank_mono (mCols_sub_le _ _)).trans
    have t := finrank_sup_add_finrank_inf_eq (mCols (flat {i} (x-D))) (mCols (flat {i} (y-D)))
    rw [finrank_mCols,finrank_mCols] at t
    have := hD _ hx
    have := hD _ hy
    omega
  · rintro ⟨E,hE⟩
    have he : D = E := by
      apply flat_injective {i}
      apply matrixCenter_unique (p.cut hi hE).image
      · rintro _ ⟨x,hx,rfl⟩
        exact hD _ hx
      · rintro _ ⟨x,hx,rfl⟩
        exact hE _ hx _
    exact hn (he.symm ▸ hE)

end IrreducibleTensorCenters
