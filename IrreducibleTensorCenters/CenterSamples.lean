module

public import IrreducibleTensorCenters.CenterTwo
public import IrreducibleTensorCenters.ExtremalBinary
public import IrreducibleTensorCenters.ModelCone
import Mathlib.Tactic.Ring

/-! # Polarization and the limits of recovery from a sample -/
@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset
variable {m n K : Type} [Field K]

theorem minorPolar_eq (M Y : Matrix m n K) (i j : m) (b c : n) :
    minorPolar M Y i j b c =
      minorTwo (M+Y) i j b c - minorTwo M i j b c - minorTwo Y i j b c := by
  simp only [minorPolar,minorTwo,Matrix.add_apply]
  ring

theorem minorPolar_bilinear (i j : m) (b c : n) :
    ∃ B : Matrix m n K →ₗ[K] Matrix m n K →ₗ[K] K,
      ∀ M Y, B M Y = minorPolar M Y i j b c := by
  refine ⟨LinearMap.mk₂ K (fun M Y => minorPolar M Y i j b c) ?_ ?_ ?_ ?_,fun _ _ => rfl⟩ <;>
    intros <;> simp only [minorPolar,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem TwoLegs.invertible_difference {t : K} (_ht : t ≠ 0) (h : t ≠ 1) :
    (Matrix.of (fun i j : Fin 2 =>
      (TwoLegs.point t - TwoLegs.point (1 : K)) (fun b => if b then j else i))).det ≠ 0 := by
  have hi : t⁻¹ ≠ 1 := by simpa
  simp [det_fin_two, TwoLegs.point,sub_eq_zero,h,hi]

namespace Sample

abbrev dims (r : ℕ) : Fin r → ℕ := fun _ => 2

theorem origin (r : ℕ) : IsCenter (Cone (dims r) K) 0 := by
  intro x hx
  rw [sub_zero]
  exact hx

theorem active_eq (r : ℕ) : active (Cone (dims r) K) = univ := by
  classical
  let S := Cone (dims r) K
  have he : finrank K (diffSpan K S) ≤ ∏ i ∈ active S, legDim S i :=
    (finrank_mono (diffSpan_le_legBox S)).trans (legBox_bound _)
  have ht : (∏ i ∈ active S, legDim S i) ≤ ∏ _i ∈ active S, 2 :=
    Finset.prod_le_prod fun i _ => legDim_le S i
  have hu := he.trans ht
  rw [prod_const] at hu
  have e : finrank K (diffSpan K S) = 2 ^ r := by
    rw [Cone.span,finrank_top,finrank_pi,Fintype.card_pi]
    simp [dims]
  rw [e] at hu
  apply eq_univ_of_card
  rw [Fintype.card_fin]
  exact le_antisymm (by simpa using (active S).card_le_univ)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu)

/-- Even three distinct points may fail the rank test on a centered family. -/
theorem failed_triple [Infinite K] {a : K} (ha : a ≠ 0) (hb : a ≠ 1) :
    ∃ (S : Set (Arr (dims 5) K)) (I : Finset (Fin 5)),
      Irred id S ∧ ConditionB S ∧ 5 ≤ (active S).card ∧ Wide S I ∧ Wide S Iᶜ ∧
      IsCenter S 0 ∧
      (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, (flat I (triDiff a x y z)).rank = 3) ∧
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        (flat I (triDiff a x y z)).rank ≤ 1 := by
  let S := Cone (dims 5) K
  let I : Finset (Fin 5) := {0,1}
  have he : active S = univ := active_eq _
  have l : Wide S I := Or.inl (by rw [he,inter_univ]; decide)
  have r : Wide S Iᶜ := Or.inl (by rw [he,inter_univ]; decide)
  have d : IsCenter S 0 := origin _
  obtain ⟨p,hp,e⟩ := (three_point_detect d (Cone.irred K _) ha hb).witness
  refine ⟨S,I,Cone.irred K _,d.condition,by rw [he]; simp,l,r,d,
    ⟨_,hp.1,_,hp.2.1,_,hp.2.2,e I l r⟩,?_⟩
  let u (t : K) : Arr (dims 5) K := fun _ => t
  have h (t : K) : u t ∈ S :=
    (simple_iff _).mpr ⟨t,fun _ _ => 1,by simp [u]⟩
  have inj : Function.Injective u := fun t s e => congrFun e (fun _ => 0)
  refine ⟨_,h 1,_,h 0,_,h a,inj.ne one_ne_zero,inj.ne ha.symm,inj.ne hb.symm,?_⟩
  rw [show triDiff a (u 1) (u 0) (u a) = u (1-a*a) by ext; simp [triDiff,u]]
  exact h _ I

/-- The pair of equations on a sample has a unique solution even though
the equations on the whole family fail at that solution. -/
theorem sample_only (K : Type) [Field K] [Infinite K] :
    ∃ (S : Set (Arr (dims 3) K)), Candidate S ∧ 3 ≤ (active S).card ∧
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
        IsSimple (z - 0) ∧
        (∀ i ∈ active S, ∀ E, PolarPair {i} x z E ∧ PolarPair {i} y z E ↔ E = 0) ∧
        ¬ CenterEquations S z 0 := by
  let S : Set (Arr (dims 3) K) := Set.univ
  have hc : Candidate S := binary_full_candidate (by simp) (fun _ => rfl)
  have he : 3 ≤ (active S).card := binary_active (by simp) (fun _ => rfl)
    (by simpa [S] using (diffSpan_submodule (⊤ : Submodule K (Arr (dims 3) K))))
  have h := active_eq (K := K) 3
  obtain ⟨p,hp,a⟩ := (recover_single_cut (Cone.irred K _) (origin 3)
    (by rw [h];simp)).witness
  have hz := origin (K := K) 3 _ hp.2.2
  exact ⟨S,hc,he,p.1,Set.mem_univ _,p.2.1,Set.mem_univ _,p.2.2,Set.mem_univ _,hz,
    fun i _ => a i (by rw [h]; simp),fun bad => hc.2.2 ⟨0,center_of_equations bad hz⟩⟩

end Sample
end IrreducibleTensorCenters
