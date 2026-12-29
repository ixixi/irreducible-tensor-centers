module

public import IrreducibleTensorCenters.Support

/-! # Dimension estimates for supports -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix
variable {ι K : Type} [Field K]

theorem separating_rows {m : Type} [Fintype m] (U : Submodule K (m → K)) :
    ∃ r : Fin (finrank K U) → m, ∀ u ∈ U, (∀ i, u (r i) = 0) → u = 0 := by
  let b := Module.finBasis K U
  let X := Matrix.of (fun i j => (b j).val i)
  have e : span K (Set.range X.col) = U := by
    have t := congrArg (Submodule.map U.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, range_subtype, ← Set.range_comp] at t
    exact t
  obtain ⟨r,hr⟩ := pick_rows X (k := finrank K U)
    (by rw [rank_eq_finrank_span_cols,e])
  let Y := X.submatrix r id
  have hy : Y.rank = Fintype.card (Fin (finrank K U)) := hr.trans (Fintype.card_fin _).symm
  have hin := mulVec_injective_of_isUnit (mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hy))
  refine ⟨r, fun u hu hz => ?_⟩
  rw [← e, ← range_mulVecLin] at hu
  obtain ⟨c,rfl⟩ := hu
  have ec : c = 0 := hin (by rw [mulVec_zero]; exact funext hz)
  rw [ec,map_zero]

variable [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {S : Set (Arr n K)}
variable {I J : Finset ι}

theorem cutSupport_union_le (S : Set (Arr n K)) (hd : Disjoint I J) :
    finrank K (cutSupport S (I ∪ J)) ≤
      finrank K (cutSupport S I) * finrank K (cutSupport S J) := by
  obtain ⟨r,hr⟩ := separating_rows (cutSupport S I)
  let T : cutSupport S (I ∪ J) →ₗ[K] (Fin (finrank K (cutSupport S I)) → cutSupport S J) :=
    { toFun := fun v i => ⟨slice J (r i) v.val,
        slice_mem_cutSupport Finset.subset_union_right v.property (r i)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    change v.val = 0
    funext a
    have eq := hr _ (slice_mem_cutSupport Finset.subset_union_left v.property a) (by
      intro i
      have vanish : v.val (splice J a (r i)) = 0 :=
        congrFun (congrArg Subtype.val (congrFun hv i)) a
      rw [slice_apply, ← cutSupport_const v.property (splice I (r i) a) a]
      rw [← cutSupport_const v.property (splice J a (r i)) a] at vanish
      have w : splice (I ∪ J) (splice I (r i) a) a = splice (I ∪ J) (splice J a (r i)) a := by
        funext j
        by_cases hi : j ∈ I
        · simp [splice, hi, Finset.disjoint_left.mp hd hi]
        · by_cases hj : j ∈ J <;> simp [splice,hi,hj]
      rw [w]
      exact vanish)
    simpa only [slice_apply,splice_self] using congrFun eq a
  simpa only [Module.finrank_pi_fintype, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using LinearMap.finrank_le_finrank_of_injective hi

theorem diffSpan_dim_le (S : Set (Arr n K)) (I : Finset ι) :
    finrank K (diffSpan K S) ≤ finrank K (cutSupport S I) * finrank K (cutSupport S Iᶜ) := by
  have h := cutSupport_union_le S (show Disjoint I Iᶜ from disjoint_compl_right)
  have e : I ∪ Iᶜ = Finset.univ := by ext; simp
  rw [e, cutSupport_univ] at h
  exact h

omit [Fintype ι] in
theorem legDim_le (S : Set (Arr n K)) (i : ι) : legDim S i ≤ n i := by
  classical
  let F : (Fin (n i) → K) →ₗ[K] Arr n K :=
    { toFun := fun u a => u (a i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have e : cutSupport S {i} ≤ LinearMap.range F := by
    rw [cutSupport_le]
    intro z _ b
    refine ⟨fun t => z (Function.update b i t), ?_⟩
    funext a
    change z (Function.update b i (a i)) = z (splice {i} a b)
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp [splice]
    · simp [splice,h]
  exact (finrank_mono e).trans (F.finrank_range_le.trans (by simp))

omit [Fintype ι] in
theorem cutSupport_empty_le (S : Set (Arr n K)) : finrank K (cutSupport S ∅) ≤ 1 := by
  have e : cutSupport S ∅ ≤ K ∙ (1 : Arr n K) := by
    rw [cutSupport_le]
    intro z _ b
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z b, ?_⟩
    funext a
    rw [slice_apply,show splice ∅ a b = b from by funext i; simp [splice]]
    simp
  exact (finrank_mono e).trans ((finrank_span_le_card _).trans (by simp))

theorem cutSupport_prod_le (S : Set (Arr n K)) (I : Finset ι) :
    finrank K (cutSupport S I) ≤ ∏ i ∈ I, legDim S i := by
  induction I using Finset.induction_on with
  | empty => simpa using cutSupport_empty_le S
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,← Finset.singleton_union]
    exact (cutSupport_union_le S (Finset.disjoint_singleton_left.mpr hi)).trans
      (Nat.mul_le_mul_left _ ih)


/-- A one-dimensional support contributes a fixed factor. -/
theorem cutSupport_drop (hd : Disjoint I J) (hj : finrank K (cutSupport S J) ≤ 1) :
    finrank K (cutSupport S (I ∪ J)) = finrank K (cutSupport S I) := by
  apply le_antisymm
  · exact (cutSupport_union_le S hd).trans
      ((Nat.mul_le_mul_left _ hj).trans (Nat.mul_one _).le)
  by_cases h : cutSupport S J = ⊥
  · have e : diffSpan K S = ⊥ := by
      have a := diffSpan_dim_le S J
      rw [h,finrank_bot,zero_mul] at a
      exact finrank_eq_zero.mp (Nat.eq_zero_of_le_zero a)
    have t : cutSupport S I ≤ ⊥ := by
      rw [cutSupport_le,e]
      rintro z hz b
      rw [show z = 0 from hz,map_zero]
      exact zero_mem _
    rw [le_bot_iff.mp t,finrank_bot]
    exact Nat.zero_le _
  obtain ⟨u,hu,nu⟩ := exists_mem_ne_zero_of_ne_bot h
  obtain ⟨b,hb⟩ : ∃ b, u b ≠ 0 := by
    by_contra! hx
    exact nu (funext hx)
  have e : K ∙ u = cutSupport S J :=
    eq_of_le_of_finrank_le (by rw [span_singleton_le_iff_mem]; exact hu)
      (by rw [finrank_span_singleton nu]; exact hj)
  suffices cutSupport S I ≤ (cutSupport S (I ∪ J)).map (slice I b) from
    (finrank_mono this).trans (finrank_map_le _ _)
  rw [cutSupport_le]
  intro z hz c
  refine ⟨(u c / u b) • slice (I ∪ J) c z, smul_mem _ _ (slice_support hz _ _), ?_⟩
  rw [map_smul]
  funext a
  have t := slice_support hz J (splice I a c)
  rw [← e,mem_span_singleton] at t
  obtain ⟨r,hr⟩ := t
  have eq1 : splice J c (splice I a c) = splice I a c := by
    funext i
    by_cases hi : i ∈ I
    · simp [splice,hi,Finset.disjoint_left.mp hd hi]
    · simp [splice,hi]
  have eq2 : splice J b (splice I a c) = splice (I ∪ J) (splice I a b) c := by
    funext i
    by_cases hi : i ∈ I
    · simp [splice,hi,Finset.disjoint_left.mp hd hi]
    · by_cases hj' : i ∈ J <;> simp [splice,hi,hj']
  have h1 := congrFun hr c
  have h2 := congrFun hr b
  simp only [Pi.smul_apply,smul_eq_mul,slice_apply,eq1,eq2] at h1 h2 ⊢
  rw [← h2,← h1,mul_left_comm,div_mul_cancel₀ _ hb]

theorem cutSupport_active_eq (S : Set (Arr n K)) (I : Finset ι) :
    finrank K (cutSupport S I) = finrank K (cutSupport S (I ∩ active S)) := by
  have h : finrank K (cutSupport S (I \ active S)) ≤ 1 := by
    apply (cutSupport_prod_le _ _).trans
    apply Finset.prod_le_one
    intro i hi
    have t := (Finset.mem_sdiff.mp hi).2
    simp [active] at t
    omega
  have e := cutSupport_drop (Finset.disjoint_sdiff_inter I (active S)).symm h
  rw [Finset.union_comm,Finset.sdiff_union_inter] at e
  exact e

end IrreducibleTensorCenters
