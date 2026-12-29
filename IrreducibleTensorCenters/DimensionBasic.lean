module

public import IrreducibleTensorCenters.DimensionNormalization
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Algebra MvPolynomial Ideal
open scoped ENat

variable {A B σ τ K : Type} [Field K] {coord : A → σ → K} {coord' : B → τ → K}
  {S T : Set A}

/-- Polynomials vanishing on the given points over the base field. -/
def pointIdeal (coord : A → σ → K) (S : Set A) : Ideal (MvPolynomial σ K) :=
  ⨅ x ∈ S, RingHom.ker (MvPolynomial.eval (coord x))

theorem mem_pointIdeal (p : MvPolynomial σ K) :
    p ∈ pointIdeal coord S ↔ ∀ x ∈ S, MvPolynomial.eval (coord x) p = 0 := by
  simp only [pointIdeal, Ideal.mem_iInf, RingHom.mem_ker]

theorem poly_eval (coord : A → σ → K) (p : MvPolynomial σ K) :
    PolyFn coord (fun x => MvPolynomial.eval (coord x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (PolyFn.const (coord := coord) c)
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (.var i)

theorem Irred.prime (hi : Irred coord S) : (pointIdeal coord S).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one, mem_pointIdeal]
    obtain ⟨x,hx⟩ := hi.nonempty
    exact fun h => one_ne_zero ((map_one _).symm.trans (h x hx))
  intro p q h
  rw [mem_pointIdeal, mem_pointIdeal]
  by_contra! bad
  obtain ⟨x,hx,hp,hq⟩ := hi.meet (poly_eval coord p) (poly_eval coord q) bad.1 bad.2
  exact mul_ne_zero hp hq ((map_mul _ _ _).symm.trans ((mem_pointIdeal _).mp h x hx))

/-- The dimension of the coordinate ring, including the empty-set convention. -/
def familyDim (coord : A → σ → K) (S : Set A) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ K ⧸ pointIdeal coord S)

theorem pointIdeal_anti (coord : A → σ → K) (h : S ⊆ T) :
    pointIdeal coord T ≤ pointIdeal coord S := fun p hp =>
  (mem_pointIdeal _).mpr fun x hx => (mem_pointIdeal p).mp hp x (h hx)

theorem familyDim_mono (coord : A → σ → K) (h : S ⊆ T) :
    familyDim coord S ≤ familyDim coord T :=
  ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective (pointIdeal_anti coord h))

theorem Irred.dim_drop (hi : Irred coord T) (h : S ⊆ T) {f : A → K}
    (hf : PolyFn coord f) (hs : ∀ x ∈ S, f x = 0) (ht : ∃ x ∈ T, f x ≠ 0) :
    familyDim coord S + 1 ≤ familyDim coord T := by
  obtain ⟨p,hp⟩ := hf.to_mv
  obtain ⟨x,hx,he⟩ := ht
  have := hi.prime
  refine ringKrullDim_succ_le_of_surjective _
    (Ideal.Quotient.factor_surjective (pointIdeal_anti coord h))
    (r := Ideal.Quotient.mk _ p) ?_ ?_
  · rw [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem,
      mem_pointIdeal]
    exact fun h => he ((hp x).symm.trans <| h x hx)
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, mem_pointIdeal]
    exact fun y hy => (hp y).trans (hs y hy)

theorem Irred.dim_open (hi : Irred coord S) {f : A → K} (hf : PolyFn coord f)
    (hne : ∃ x ∈ S, f x ≠ 0) : familyDim coord {x ∈ S | f x ≠ 0} = familyDim coord S := by
  have h : pointIdeal coord {x ∈ S | f x ≠ 0} = pointIdeal coord S := by
    refine le_antisymm ?_ (pointIdeal_anti _ fun _ hx => hx.1)
    intro p hp
    rw [mem_pointIdeal]
    by_contra! bad
    obtain ⟨x,hx,hf',hp'⟩ := hi.meet hf (poly_eval coord p) hne bad
    exact hp' ((mem_pointIdeal _).mp hp x ⟨hx,hf'⟩)
  unfold familyDim
  rw [h]

theorem familyDim_univ (K : Type) [Field K] [Infinite K] (σ : Type) [Fintype σ] :
    familyDim id (Set.univ : Set (σ → K)) = (Fintype.card σ : ℕ) := by
  let I := pointIdeal id (Set.univ : Set (σ → K))
  have hinj : Function.Injective (Ideal.Quotient.mk I) := by
    intro p q h
    have hv := Ideal.Quotient.eq_zero_iff_mem.mp <| show Ideal.Quotient.mk I (p - q) = 0 by
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp <| MvPolynomial.funext fun x =>
      ((mem_pointIdeal _).mp hv x (Set.mem_univ _)).trans (map_zero _).symm
  let e := RingEquiv.ofBijective (Ideal.Quotient.mk I) ⟨hinj, Ideal.Quotient.mk_surjective⟩
  change ringKrullDim (MvPolynomial σ K ⧸ I) = _
  rw [← ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card]


/-- Clearing denominators before evaluating a polynomial on a rational chart. -/
theorem clear_chart {L : Type} [Field L] [Algebra K L] (q : MvPolynomial σ K →ₐ[K] L)
    (E : MvPolynomial τ K →ₐ[K] L) (F : A → B)
    (h : ∀ i, ∃ f g : MvPolynomial σ K, E (X i) * q g = q f ∧
      ∀ x ∈ S, eval (coord x) g ≠ 0 ∧ coord' (F x) i * eval (coord x) g = eval (coord x) f)
    (p : MvPolynomial τ K) : ∃ f g : MvPolynomial σ K, E p * q g = q f ∧
      ∀ x ∈ S, eval (coord x) g ≠ 0 ∧
        eval (coord' (F x)) p * eval (coord x) g = eval (coord x) f := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c, 1, ?_, fun _ _ => by simp⟩
    rw [map_one, mul_one]
    exact (E.commutes c).trans (q.commutes c).symm
  | add p r hp hr =>
    obtain ⟨f,g,he,hs⟩ := hp
    obtain ⟨u,v,hd,ht⟩ := hr
    refine ⟨f*v+u*g, g*v, ?_, ?_⟩
    · rw [map_add, map_mul, map_add, map_mul, map_mul, ← he, ← hd]; ring
    intro x hx
    obtain ⟨hg,hf⟩ := hs x hx
    obtain ⟨hv,hu⟩ := ht x hx
    rw [map_mul, map_add, map_add, map_mul, map_mul, ← hf, ← hu]
    exact ⟨mul_ne_zero hg hv, by ring⟩
  | mul_X p i hp =>
    obtain ⟨f,g,he,hs⟩ := hp
    obtain ⟨u,v,hd,ht⟩ := h i
    refine ⟨f*u,g*v,?_,?_⟩
    · rw [map_mul,map_mul,map_mul,← he,← hd]; ring
    intro x hx
    obtain ⟨hg,hf⟩ := hs x hx
    obtain ⟨hv,hu⟩ := ht x hx
    rw [map_mul, map_mul, eval_X, map_mul, ← hf, ← hu]
    exact ⟨mul_ne_zero hg hv, by ring⟩

theorem Irred.dim_image_le [Finite σ] [Finite τ] (hi : Irred coord S) (F : A → B)
    (h : ∀ i, ∃ f g, PolyFn coord f ∧ PolyFn coord g ∧ ∀ x ∈ S,
      g x ≠ 0 ∧ coord' (F x) i * g x = f x) :
    familyDim coord' (F '' S) ≤ familyDim coord S := by
  let I := pointIdeal coord S
  let J := pointIdeal coord' (F '' S)
  have : I.IsPrime := hi.prime
  let R := MvPolynomial σ K ⧸ I
  let L := FractionRing R
  let q := (IsScalarTower.toAlgHom K R L).comp (Ideal.Quotient.mkₐ K I)
  have hz (p : MvPolynomial σ K) : q p = 0 ↔ ∀ x ∈ S, eval (coord x) p = 0 := by
    change algebraMap R L (Ideal.Quotient.mk I p) = 0 ↔ _
    rw [← map_zero (algebraMap R L), (IsFractionRing.injective R L).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact mem_pointIdeal _
  obtain ⟨w,hw⟩ := hi.nonempty
  have hc (i) : ∃ a b : MvPolynomial σ K, ∀ x ∈ S,
      eval (coord x) b ≠ 0 ∧ coord' (F x) i * eval (coord x) b = eval (coord x) a := by
    obtain ⟨f,g,hf,hg,he⟩ := h i
    obtain ⟨a,ha⟩ := hf.to_mv
    obtain ⟨b,hb⟩ := hg.to_mv
    exact ⟨a,b,fun x hx => by rw [ha, hb]; exact he x hx⟩
  choose a b he using hc
  let E := aeval (R := K) (fun i => q (a i) / q (b i))
  have hker (p : MvPolynomial τ K) : p ∈ J ↔ E p = 0 := by
    obtain ⟨u,v,hv,hu⟩ := clear_chart (S := S) (coord := coord) (coord' := coord') q E F
      (fun i => ⟨a i,b i, by
        dsimp [E]
        rw [aeval_X]
        exact div_mul_cancel₀ _ (fun e => (he i w hw).1 ((hz _).mp e w hw)),he i⟩) p
    have hn : q v ≠ 0 := fun e => (hu w hw).1 ((hz _).mp e w hw)
    rw [← mul_eq_zero_iff_right hn, hv, hz]
    change p ∈ pointIdeal coord' (F '' S) ↔ _
    rw [mem_pointIdeal]
    constructor
    · intro hp x hx
      rw [← (hu x hx).2, hp (F x) ⟨x,hx,rfl⟩, zero_mul]
    · rintro hp _ ⟨x,hx,rfl⟩
      exact (mul_eq_zero.mp ((hu x hx).2.trans <| hp x hx)).resolve_right (hu x hx).1
  let f := Ideal.Quotient.liftₐ J E (fun p => (hker p).mp)
  have hinj : Function.Injective f := by
    intro x y e
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (x - y)
    have he : f (Ideal.Quotient.mk J a) = 0 := by rw [ha,map_sub,e,sub_self]
    apply sub_eq_zero.mp
    rw [← ha, Ideal.Quotient.eq_zero_iff_mem, hker]
    exact he
  have : J.IsPrime := by
    have e : J = RingHom.ker E := Ideal.ext fun p => (hker p).trans RingHom.mem_ker.symm
    rw [e]; exact RingHom.ker_isPrime E
  exact krull_le_fraction (T := R) f hinj

theorem Irred.dim_poly_le [Finite σ] [Finite τ] (hi : Irred coord S) (F : A → B)
    (h : ∀ i, PolyFn coord (fun x => coord' (F x) i)) :
    familyDim coord' (F '' S) ≤ familyDim coord S :=
  hi.dim_image_le F fun i => ⟨_,_,h i,.const 1,fun _ _ => ⟨one_ne_zero,mul_one _⟩⟩

end IrreducibleTensorCenters
