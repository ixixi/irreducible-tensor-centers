module

public import IrreducibleTensorCenters.RigidSubfamily

/-! # Interpolation on a two-factor support with fixed factors -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Matrix Module Submodule Two
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {i : ι}

namespace Grid

/-- One choice of pivot for all inactive axes. -/
structure Pivot (S : Set (Arr n K)) where
  b : Word n
  w : Arr n K
  mem : w ∈ diffSpan K S
  ne : w b ≠ 0

theorem pivot_exists (hd : Detects S I) : Nonempty (Pivot S) := by
  obtain ⟨z,hz,hr⟩ := hd
  by_contra he
  have eq : z = 0 := funext fun i => by
    by_contra h
    exact he ⟨⟨i,z,hz,h⟩⟩
  rw [eq,show flat I (0 : Arr n K) = 0 by rfl,rank_zero] at hr
  omega

namespace Pivot

variable (p : Pivot S)

def v (i : ι) (t : Fin (n i)) : K := (p.w p.b)⁻¹ * p.w (Function.update p.b i t)

omit [Fintype ι] in
theorem v_ne (i : ι) : p.v i ≠ 0 := by
  intro h
  have t := congrFun h (p.b i)
  simp [v,p.ne] at t

theorem factor (hi : i ∉ active S) {u : Arr n K} (hu : u ∈ cutSupport S {i}) (y : Word n) :
    u y = p.v i (y i) * u p.b := by
  have h : legDim S i ≤ 1 := by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  let z := slice {i} p.b p.w
  have hz : z ∈ cutSupport S {i} := slice_support p.mem _ _
  have hzb : z p.b = p.w p.b := by simp [z]
  have hne : z ≠ 0 := fun e => p.ne (hzb.symm.trans (congrFun e p.b))
  have eq : K ∙ z = cutSupport S {i} :=
    eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hz)
      (by rw [finrank_span_singleton hne];exact h)
  rw [← eq,mem_span_singleton] at hu
  obtain ⟨r,rfl⟩ := hu
  have t : Function.update p.b i (y i) = splice {i} y p.b := by
    funext j
    by_cases h : j = i
    · subst j; simp [splice]
    · simp [splice,h]
  simp only [Pi.smul_apply,smul_eq_mul,hzb,v,t]
  change r * z y = ((p.w p.b)⁻¹ * z y) * (r * p.w p.b)
  rw [mul_mul_mul_comm,mul_comm ((p.w p.b)⁻¹ * r),mul_assoc,
    mul_inv_cancel_left₀ p.ne]
  ring

def fixed (J : Finset ι) (y : Word n) : K := ∏ j ∈ J, p.v j (y j)

theorem factors {u : Arr n K} (hu : u ∈ cutSupport S I)
    {J : Finset ι} (hle : J ⊆ I) (hoff : ∀ j ∈ J, j ∉ active S) (y : Word n) :
    u y = p.fixed J y * u (splice J p.b y) := by
  induction J using Finset.induction_on generalizing y with
  | empty =>
    have e : splice ∅ p.b y = y := by funext i;simp [splice]
    simp [fixed,e]
  | @insert j J hj ih =>
    obtain ⟨hjI,hJI⟩ := insert_subset_iff.mp hle
    have hh := p.factor (hoff j (mem_insert_self _ _))
      (slice_mem_cutSupport (singleton_subset_iff.mpr hjI) hu y) y
    simp only [slice_apply,splice_self] at hh
    have eq : splice J p.b (splice {j} p.b y) = splice (insert j J) p.b y := by
      funext k
      by_cases h : k = j
      · subst k; simp [splice,hj]
      · simp [splice,h]
    have eq' : p.fixed J (splice {j} p.b y) = p.fixed J y := by
      apply prod_congr rfl
      intro k hk
      have h : k ≠ j := by rintro rfl;exact hj hk
      simp [splice,h]
    rw [hh,ih hJI (fun k hk => hoff k (mem_insert_of_mem hk)),eq,eq',← mul_assoc]
    simp [fixed,prod_insert hj]

theorem solo {u : Arr n K} (hu : u ∈ cutSupport S I)
    (hi : I ∩ active S = {i}) (y : Word n) :
    u y = p.fixed (I.erase i) y * u (Function.update p.b i (y i)) := by
  have h : ∀ j ∈ I.erase i, j ∉ active S := by
    intro j hj ha
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have t := mem_inter.mpr ⟨hj,ha⟩
    rw [hi,mem_singleton] at t
    exact ne t
  rw [p.factors hu (erase_subset _ _) h]
  have eq : splice I (splice (I.erase i) p.b y) p.b = Function.update p.b i (y i) := by
    have hiI : i ∈ I := (mem_inter.mp (show i ∈ I ∩ active S by simp [hi])).1
    funext j
    by_cases hj : j = i
    · subst j; simp [splice,hiI]
    · by_cases ht : j ∈ I <;> simp [splice,hj,ht]
  rw [← eq,cutSupport_const hu]

theorem interpolate {r : Fin 2 → Word n} (hr : Samples (cutSupport S I) r)
    (hd : finrank K (cutSupport S I) = 2) (hi : I ∩ active S = {i}) :
    ∃ A : Matrix (Fin (n i)) (Fin 2) K, LinearIndependent K A.col ∧
      ∀ u ∈ cutSupport S I, ∀ y : Word n, u y =
        p.fixed (I.erase i) y * ∑ t, A (y i) t * u (r t) := by
  let R : cutSupport S I →ₗ[K] (Fin 2 → K) :=
    { toFun := fun u t => u.val (r t)
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have inj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    exact Subtype.ext (hr _ u.property (congrFun hu))
  have sur : Function.Surjective R := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    simp [hd]
  choose z hz using fun t : Fin 2 => sur (Pi.single t 1)
  have hv (s t : Fin 2) : (z t).val (r s) = if s = t then 1 else 0 := by
    simpa [R,Pi.single_apply] using congrFun (hz t) s
  let A : Matrix (Fin (n i)) (Fin 2) K :=
    Matrix.of fun a t => (z t).val (Function.update p.b i a)
  have eq (s t : Fin 2) :
      p.fixed (I.erase i) (r s) * A (r s i) t = if s = t then 1 else 0 :=
    (p.solo (z t).property hi (r s)).symm.trans (hv s t)
  refine ⟨A,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc s
    have h := congrArg (fun v : Fin (n i) → K => p.fixed (I.erase i) (r s) * v (r s i)) hc
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
      Pi.zero_apply,mul_zero,mul_sum] at h
    simp_rw [mul_left_comm (p.fixed _ _) (c _),eq] at h
    simpa using h
  intro u hu y
  have ut : u = ∑ t, u (r t) • (z t).val := by
    apply sub_eq_zero.mp
    apply hr _ (sub_mem hu (Submodule.sum_mem _ fun t _ => smul_mem _ _ (z t).property))
    intro s
    fin_cases s <;> simp [hv]
  rw [p.solo hu hi]
  congr 1
  exact (congrFun ut _).trans (by simp [A,Finset.sum_apply,mul_comm])

end Pivot

variable {g : Grid S I} {p : Pivot S}

/-- The two independent column pairs are in the original ambient spaces. -/
structure Frame (p : Pivot S) (g : Grid S I) where
  j : ι
  diff : g.i ≠ j
  eq : I ∩ active S = {g.i,j}
  A : Matrix (Fin (n g.i)) (Fin 2) K
  B : Matrix (Fin (n j)) (Fin 2) K
  ha : LinearIndependent K A.col
  hb : LinearIndependent K B.col
  read : ∀ u ∈ cutSupport S I, ∀ y : Word n,
    u y = p.fixed (I \ active S) y * (A * g.read u * B.transpose) (y g.i) (y j)

theorem frame_exists (p : Pivot S) (g : Grid S I) (d : DoubleSide S I) :
    Nonempty (Frame p g) := by
  obtain ⟨j,ne,he⟩ : ∃ j, g.i ≠ j ∧ I ∩ active S = {g.i,j} := by
    obtain ⟨j,k,hjk,e,_⟩ := d
    have hi := g.hi
    rw [e,mem_insert,mem_singleton] at hi
    rcases hi with h|h
    · exact ⟨k,h ▸ hjk,by rw [h,e]⟩
    · exact ⟨j,h ▸ hjk.symm,by rw [h,e,pair_comm]⟩
  have hj : I.erase g.i ∩ active S = {j} := by
    ext k
    rw [mem_inter,mem_erase,and_assoc,← mem_inter,he,mem_insert,mem_singleton]
    by_cases hk : k = g.i
    · subst k;simp [ne]
    · simp [hk]
  have hi := mem_inter.mp g.hi
  have his : {g.i} ∩ active S = ({g.i} : Finset ι) :=
    inter_eq_left.mpr (singleton_subset_iff.mpr hi.2)
  have hdim : legDim S g.i = 2 := by
    obtain ⟨r,s,_,e,hr,hs⟩ := d
    have ht := g.hi
    rw [e,mem_insert,mem_singleton] at ht
    rcases ht with ht|ht <;> rw [ht] <;> assumption
  obtain ⟨A,hA,hAr⟩ := p.interpolate g.row hdim his
  obtain ⟨B,hB,hBr⟩ := p.interpolate g.col g.rest hj
  have hrest : (I.erase g.i).erase j = I \ active S := by
    ext a
    have t : a ∈ I ∧ a ∈ active S ↔ a = g.i ∨ a = j := by
      rw [← mem_inter,he,mem_insert,mem_singleton]
    simp only [mem_erase,mem_sdiff]
    constructor
    · rintro ⟨hj,hg,hI⟩
      exact ⟨hI,fun ha => (t.mp ⟨hI,ha⟩).elim hg hj⟩
    · rintro ⟨hI,ha⟩
      exact ⟨fun sj => ha (t.mpr (.inr sj)).2,fun sg => ha (t.mpr (.inl sg)).2,hI⟩
  refine ⟨⟨j,ne,he,A,B,hA,hB,?_⟩⟩
  intro u hu y
  have h1 := hAr _ (slice_mem_cutSupport (singleton_subset_iff.mpr hi.1) hu y) y
  simp only [slice_apply,splice_self,erase_singleton] at h1
  have hf : p.fixed ∅ y = 1 := prod_empty
  rw [hf,one_mul] at h1
  have h2 (a : Fin 2) : u (splice {g.i} (g.r a) y) =
      p.fixed (I \ active S) y * ∑ b, B (y j) b * g.read u a b := by
    have t := hBr _ (slice_mem_cutSupport (erase_subset _ _) hu (g.r a)) y
    have eq (z : Word n) :
        u (splice (I.erase g.i) z (g.r a)) = u (splice {g.i} (g.r a) z) := by
      rw [← cutSupport_const hu (splice {g.i} (g.r a) z) (g.r a)]
      congr 1
      funext k
      by_cases hk : k = g.i
      · subst k;simp [splice,hi.1]
      · by_cases h : k ∈ I <;> simp [splice,h,hk]
    simp only [slice_apply,eq,hrest] at t
    exact t
  rw [h1]
  simp_rw [h2]
  simp only [Matrix.mul_apply,transpose_apply,mul_sum,sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end Grid
end IrreducibleTensorCenters
