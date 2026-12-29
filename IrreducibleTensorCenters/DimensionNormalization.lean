module

public import IrreducibleTensorCenters.Geometry
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Algebra MvPolynomial Ideal
open scoped Cardinal ENat

/-- Incomparability gives one inequality. Lifting chains gives the reverse one. -/
theorem integral_krull (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S] :
    ringKrullDim S = ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  have hm : StrictMono f := fun _ _ h => Ideal.IsIntegral.under_lt_under (R := R)
    ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h)
  apply le_antisymm (Order.krullDim_le_of_strictMono f hm)
  have hstep : ∀ (x : PrimeSpectrum S) (y : PrimeSpectrum R), f x < y →
      ∃ z > x, f z = y := by
    intro x y h
    obtain ⟨J, hJ, hp, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      y.asIdeal x.asIdeal ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h.le)
    let z : PrimeSpectrum S := ⟨J, hp⟩
    have he' : f z = y := PrimeSpectrum.ext he
    exact ⟨z, lt_of_le_of_ne hJ (fun hx => h.ne <| by rw [hx, he']), he'⟩
  have hbound : ∀ (n : ℕ) (x : PrimeSpectrum S), Order.coheight x ≤ n →
      Order.coheight (f x) ≤ n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [Order.coheight_le_coe_iff] at hx ⊢
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hstep x y hy
      exact (not_lt_of_ge (show (↑(0 : ℕ) : ℕ∞) ≤ Order.coheight z from by simp)
        (hx z hz)).elim
    | succ n ih =>
      intro x hx
      rw [Order.coheight_le_coe_iff] at hx ⊢
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hstep x y hy
      simp only [Nat.cast_succ, ENat.lt_natCast_add_one_iff] at hx ⊢
      exact ih z (hx z hz)
  have hbot : f ⊥ = ⊥ := PrimeSpectrum.ext (Ideal.under_bot R S)
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
  rw [← Order.coheight_bot_eq_krullDim, ← Order.coheight_bot_eq_krullDim, WithBot.coe_le_coe,
    ← hbot]
  generalize hh : Order.coheight (⊥ : PrimeSpectrum S) = t
  cases t using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact hbound _ _ hh.le

theorem normalized_dimension (K S : Type) [Field K] [CommRing S] [IsDomain S]
    [Algebra K S] [Algebra.FiniteType K S] :
    ∃ d : ℕ, ringKrullDim S = d ∧ Algebra.trdeg K S = d := by
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K S
  let := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral (MvPolynomial (Fin d) K) S := ⟨hint⟩
  let : FaithfulSMul (MvPolynomial (Fin d) K) S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let : IsScalarTower K (MvPolynomial (Fin d) K) S :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  refine ⟨d, ?_, ?_⟩
  · rw [integral_krull (MvPolynomial (Fin d) K) S,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  · have h := (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp
      (A := S)
    simpa using h.cardinalMk_eq_trdeg.symm

theorem krull_le_fraction {K S T : Type} [Field K] [CommRing S] [CommRing T]
    [IsDomain S] [IsDomain T] [Algebra K S] [Algebra K T] [Algebra.FiniteType K S]
    [Algebra.FiniteType K T] (f : S →ₐ[K] FractionRing T) (hf : Function.Injective f) :
    ringKrullDim S ≤ ringKrullDim T := by
  obtain ⟨m, hm, hm'⟩ := normalized_dimension K S
  obtain ⟨n, hn, hn'⟩ := normalized_dimension K T
  obtain ⟨ι, hι⟩ := exists_isTranscendenceBasis K T
  have htr := trdeg_le_of_injective f hf
  have := IsLocalization.isAlgebraic (FractionRing T) (nonZeroDivisors T)
  have hfb := hι.algebraMap_comp (A := FractionRing T)
  rw [← hfb.cardinalMk_eq_trdeg,
    hι.cardinalMk_eq_trdeg, hm', hn'] at htr
  rw [hm, hn]
  exact_mod_cast htr

end IrreducibleTensorCenters
