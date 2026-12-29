module

public import IrreducibleTensorCenters.ExtremalInvariant
public import IrreducibleTensorCenters.RealizeFourChart

/-! # Arbitrary subfamilies of the normalized four-axis model -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FourChart

open Matrix Module Submodule Two Finset Tangent
variable {K : Type} [Field K] {T : Set (A K)}

theorem model_condition_subset (ht : T ⊆ model K) : ConditionB T :=
  fun _ hx _ hy => model_condition K _ (ht hx) _ (ht hy)

/-- Affine spanning suffices. No irreducibility assumption is needed. -/
theorem model_subfamily [Infinite K] (ht : T ⊆ model K)
    (hh : 9 ≤ finrank K (diffSpan K T)) :
    diffSpan K T = (LinearMap.range symPull).map pack ∧ ¬ ∃ C, IsCenter T C := by
  have eq : diffSpan K T = diffSpan K (model K) := by
    refine eq_of_le_of_finrank_le (span_le.mpr ?_) ((model_dim K).le.trans hh)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact sub_mem_diffSpan K (ht hx) (ht hy)
  refine ⟨eq.trans ?_,?_⟩
  · rw [model,diffSpan_image,squares_direction]
  obtain ⟨z,hz,hr⟩ := model_rank K
  have hd : Detects T cut := ⟨z,eq.symm ▸ hz,by omega⟩
  rintro ⟨C,hC⟩
  have zero : C = 0 := by
    apply flat_injective cut
    apply matrixCenter_unique hd.image
    · rintro _ ⟨x,hx,rfl⟩
      exact hC _ hx _
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨_,⟨P,_,rfl⟩,rfl⟩ := ht hx
      rw [show flat cut (0 : A K) = 0 from rfl,sub_zero,pack_square]
      exact pair_rank _ _
  subst C
  obtain ⟨x,hx⟩ := nonempty_of_nine (S := T) (K := K) (by rw [eq,model_dim])
  obtain ⟨_,⟨P,hp,rfl⟩,rfl⟩ := ht hx
  have h := hC _ hx
  rw [sub_zero,pack_square] at h
  exact pair_nonsimple hp (det_smul_ne (inv_ne_zero hp) hp) h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable (e : Fin 4 ↪ ι) (L : (i : ι) → Matrix (Fin (n i)) (Fin 2) K)

omit [Fintype ι] [DecidableEq ι] in
def slot (z : Word shape) (i : ι) : Fin 2 :=
  Function.extend e z (fun _ => 0) i

omit [Fintype ι] [DecidableEq ι] in
theorem slot_apply (z : Word shape) (i : Fin 4) : slot e z (e i) = z i :=
  e.injective.extend_apply _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem slot_off (z : Word shape) {i : ι} (hi : i ∉ Set.range e) : slot e z i = 0 :=
  Function.extend_apply' _ _ _ hi

/-- The four source axes can occupy any four distinct slots. At each remaining
slot, column zero of its matrix gives the fixed vector. -/
def insertAxes : A K →ₗ[K] Arr n K where
  toFun x y := ∑ z : Word shape, (∏ i, L i (y i) (slot e z i)) * x z
  map_add' x y := by
    funext z
    simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    funext z
    simp [Finset.mul_sum,mul_left_comm]

theorem rank_insertAxes (w : A K) (J : Finset ι) :
    (flat J (insertAxes e L w)).rank ≤
      (flat (univ.filter (fun i => e i ∈ J)) w).rank := by
  let c : Word shape := fun _ => 0
  let I := univ.filter (fun i => e i ∈ J)
  let U := {x // Inside c I x}
  let V := {y // Inside c Iᶜ y}
  let : Fintype U := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  let F : Matrix (Word n) U K := of fun x u => ∏ j ∈ J, L j (x j) (slot e u.val j)
  let G : Matrix V (Word n) K := of fun v y => ∏ j ∈ Jᶜ, L j (y j) (slot e v.val j)
  let C : Matrix U V K := (flat I w).submatrix Subtype.val Subtype.val
  have eq : flat J (insertAxes e L w) = F * C * G := by
    ext x y
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply,Finset.sum_mul]
    rw [← Fintype.sum_prod_type_right',← Equiv.sum_comp (splitIndices c I)]
    change (∑ z : Word shape, (∏ j, L j (splice J x y j) (slot e z j)) * w z) = _
    apply sum_congr rfl
    intro z _
    have ea : ∏ j ∈ J, L j (splice J x y j) (slot e z j) = F x (splitIndices c I z).1 := by
      apply prod_congr rfl
      intro j hj
      by_cases h : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := h
        simp [slot_apply,splice,hj,splitIndices,part,I]
      · simp [slot_off e _ h,splice,hj]
    have eb : ∏ j ∈ Jᶜ, L j (splice J x y j) (slot e z j) = G (splitIndices c I z).2 y := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_compl.mp hj
      by_cases h : j ∈ Set.range e
      · obtain ⟨i,rfl⟩ := h
        simp [slot_apply,splice,hj',splitIndices,part,I]
      · simp [slot_off e _ h,splice,hj']
    have ec : C (splitIndices c I z).1 (splitIndices c I z).2 = w z :=
      congrArg w ((splitIndices c I).left_inv z)
    rw [← prod_mul_prod_compl J,ea,eb,ec]
    ac_rfl
  rw [eq]
  exact (rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))

variable {S : Set (Arr n K)} (D : Arr n K)

theorem transformed_condition (hs : S ⊆ (fun x => insertAxes e L x - D) '' model K) :
    ConditionB S := by
  intro x hx y hy J
  obtain ⟨a,ha,rfl⟩ := hs hx
  obtain ⟨b,hb,rfl⟩ := hs hy
  rw [sub_sub_sub_cancel_right,← map_sub]
  exact (rank_insertAxes e L _ J).trans (model_condition K _ ha _ hb _)

variable (B : (i : ι) → Matrix (Fin 2) (Fin (n i)) K)

/-- Contract the unused axes and read the four chosen slots. -/
def recoverAxes : Arr n K →ₗ[K] A K where
  toFun w z := ∑ y : Word n, (∏ i, B i (slot e z i) (y i)) * w y
  map_add' x y := by
    funext z
    simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    funext z
    simp [Finset.mul_sum,mul_left_comm]

theorem recover_simple {x : Arr n K} (hx : IsSimple x) : IsSimple (recoverAxes e B x) := by
  obtain ⟨a,v,hv⟩ := (simple_iff x).mp hx
  let f (j : ι) (t : Fin 2) := ∑ i, B j t i * v j i
  have hf (z : Word shape) : recoverAxes e B x z = a * ∏ j, f j (slot e z j) := by
    unfold f
    rw [Fintype.prod_sum (fun j i => B j (slot e z j) i * v j i),Finset.mul_sum]
    change (∑ y : Word n, (∏ i, B i (slot e z i) (y i)) * x y) = _
    apply sum_congr rfl
    intro y _
    rw [hv,prod_mul_distrib]
    ac_rfl
  intro I
  apply rank_one_iff_exchange.mpr
  intro p q
  simp only [hf]
  rw [mul_mul_mul_comm a _ a _,mul_mul_mul_comm a _ a _,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    by_cases hi : i ∈ I <;> simp [slot_apply,splice,hi,mul_comm]
  · simp [slot_off e _ h]

omit [Fintype ι] [DecidableEq ι] in
theorem slot_dual (hl : ∀ i ∈ Set.range e, LinearIndependent K (L i).col)
    (hv : ∀ i ∉ Set.range e, (L i).col 0 ≠ 0) (i : ι) :
    ∃ U : Matrix (Fin 2) (Fin (n i)) K, ∀ x z : Word shape,
      (∑ j, U (slot e x i) j * L i j (slot e z i)) =
        if slot e x i = slot e z i then 1 else 0 := by
  by_cases h : i ∈ Set.range e
  · obtain ⟨g,hg⟩ := (L i).mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr (hl i h)))
    refine ⟨LinearMap.toMatrix' g,fun x z => ?_⟩
    change (LinearMap.toMatrix' g *ᵥ (L i).col (slot e z i)) (slot e x i) = _
    rw [LinearMap.toMatrix'_mulVec,← Matrix.mulVec_single_one]
    have e1 := DFunLike.congr_fun hg (Pi.single (slot e z i) 1)
    change g ((L i) *ᵥ Pi.single (slot e z i) 1) = Pi.single (slot e z i) 1 at e1
    rw [e1]
    simp [Pi.single_apply]
  obtain ⟨r,hr⟩ := Function.ne_iff.mp (hv i h)
  change L i r 0 ≠ 0 at hr
  refine ⟨of fun _ j => if j = r then (L i r 0)⁻¹ else 0,fun x z => ?_⟩
  simp [slot_off e _ h,ite_mul,hr]

theorem recover_insert (hb : ∀ i, ∀ x z : Word shape,
        (∑ j, B i (slot e x i) j * L i j (slot e z i)) =
          if slot e x i = slot e z i then 1 else 0)
    (w : A K) : recoverAxes e B (insertAxes e L w) = w := by
  funext x
  change (∑ y : Word n, (∏ i, B i (slot e x i) (y i)) *
    ∑ z : Word shape, (∏ j, L j (y j) (slot e z j)) * w z) = w x
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  have expand (z : Word shape) :
      (∑ y : Word n, (∏ i, B i (slot e x i) (y i)) * (∏ i, L i (y i) (slot e z i))) =
        if x = z then 1 else 0 := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => B i (slot e x i) j * L i j (slot e z i))]
    simp_rw [hb]
    split
    · next he => simp [he]
    · next he =>
        obtain ⟨r,hr⟩ := Function.ne_iff.mp he
        exact prod_eq_zero (mem_univ (e r)) (by simp [slot_apply,hr])
  simp_rw [← Finset.sum_mul,expand]
  simp [ite_mul]

/-- The direction space in ambient coordinates is the embedded crossed
symmetric product. The hypotheses on the four maps and the fixed vectors
give a simultaneous linear retraction that takes simple tensors to simple tensors. -/
theorem transformed_converse [Infinite K]
    (hl : ∀ i ∈ Set.range e, LinearIndependent K (L i).col)
    (hv : ∀ i ∉ Set.range e, (L i).col 0 ≠ 0)
    (hs : S ⊆ (fun x => insertAxes e L x - D) '' model K)
    (hh : finrank K (diffSpan K S) = 9) :
    ConditionB S ∧ (¬ ∃ C, IsCenter S C) ∧
      diffSpan K S = ((LinearMap.range symPull).map pack).map (insertAxes e L) := by
  let T : Set (A K) := {x ∈ model K | insertAxes e L x - D ∈ S}
  have eq : S = (fun y => y - D) '' (insertAxes e L '' T) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := hs hy
      exact ⟨_,⟨x,⟨hx,hy⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact hx.2
  have ed : diffSpan K S = (diffSpan K T).map (insertAxes e L) := by
    rw [eq,diffSpan_translate,diffSpan_image]
  have ht : T ⊆ model K := fun _ hx => hx.1
  obtain ⟨hd,hn⟩ := model_subfamily ht
    (hh.ge.trans (ed ▸ Submodule.finrank_map_le _ _))
  refine ⟨transformed_condition e L D hs,?_,by rw [ed,hd]⟩
  choose U hu using slot_dual e L hl hv
  rintro ⟨C,hC⟩
  apply hn
  refine ⟨recoverAxes e U (D+C),fun x hx => ?_⟩
  have hc := recover_simple e U (hC _ hx.2)
  rw [sub_sub,map_sub,recover_insert e L U hu] at hc
  exact hc

end IrreducibleTensorCenters.FourChart

