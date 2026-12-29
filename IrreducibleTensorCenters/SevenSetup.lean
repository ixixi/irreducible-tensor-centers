module

public import IrreducibleTensorCenters.RigidConverse
public import IrreducibleTensorCenters.RealizeChart
import Mathlib.Tactic.LinearCombination

/-! # A chart criterion for the two threshold examples -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
namespace FourChart
open Matrix Module Submodule Two Finset
open scoped Kronecker

abbrev shape : Fin 4 → ℕ := fun _ => 2
abbrev A (K : Type) := Arr shape K
abbrev cut : Finset (Fin 4) := {0,1}
abbrev cell (i j k l : Fin 2) : Word shape := ![i,j,k,l]
variable {K : Type} [Field K]

def pair (P Q : M K) : A K := fun w => P (w 0) (w 1) * Q (w 2) (w 3)

theorem pair_rank (P Q : M K) : (flat cut (pair P Q)).rank ≤ 1 := by
  have e : flat cut (pair P Q) = vecMulVec
      (fun w : Word shape => P (w 0) (w 1)) (fun w : Word shape => Q (w 2) (w 3)) := by
    ext i j
    simp [pair,splice,cut,vecMulVec_apply]
  rw [e]
  exact rank_vecMulVec_le _ _

theorem pair_nonsimple {P Q : M K} (hp : P.det ≠ 0) (hq : Q.det ≠ 0) :
    ¬ IsSimple (pair P Q) := by
  obtain ⟨i,j,hij⟩ : ∃ i j, Q i j ≠ 0 := by
    by_contra! t
    exact hq (by rw [show Q = 0 from Matrix.ext t]; simp)
  intro h
  have t := rank_one_iff_exchange.mp (h {0}) (cell 0 0 i j) (cell 1 1 i j)
  apply mul_ne_zero hp (mul_ne_zero hij hij)
  change P 0 0 * Q i j * (P 1 1 * Q i j) = P 0 1 * Q i j * (P 1 0 * Q i j) at t
  rw [det_fin_two]
  linear_combination t

theorem basic_rank (X : A K)
    (hr : (flat cut X).rank ≤ 2)
    (h1 : (flat {0,2} X).rank ≤ 2) (h2 : (flat {0,3} X).rank ≤ 2)
    (J : Finset (Fin 4)) : (flat J X).rank ≤ 2 := by
  have h (I) : (flat I X).rank ≤ finrank K (cutSupport {X,0} I) := by
    have hm : X ∈ diffSpan K {X,0} := by
      simpa using sub_mem_diffSpan K (show X ∈ ({X,0} : Set (A K)) by simp) (show (0 : A K) ∈ {X,0} by simp)
    exact rank_le_of_colBlock (X := flat I X) fun b => slice_support hm _ b
  have small (I : Finset (Fin 4)) (hi : I = ∅ ∨ ∃ i, I = {i}) : (flat I X).rank ≤ 2 := by
    rcases hi with rfl|⟨i,rfl⟩
    · exact (h _).trans ((cutSupport_empty_le _).trans (by decide))
    · exact (h _).trans (legDim_le _ _)
  have test (I : Finset (Fin 4)) (hi : 0 ∈ I) : (flat I X).rank ≤ 2 := by
    have cases : ∀ I : Finset (Fin 4), 0 ∈ I →
        I = cut ∨ I = {0,2} ∨ I = {0,3} ∨ I = {0} ∨ Iᶜ = ∅ ∨ ∃ i, Iᶜ = {i} := by decide
    rcases cases I hi with rfl|rfl|rfl|rfl|e
    · exact hr
    · exact h1
    · exact h2
    · exact small _ (.inr ⟨0,rfl⟩)
    rw [← rank_transpose,← flat_compl]
    exact small _ e
  by_cases he : 0 ∈ J
  · exact test J he
  rw [← rank_transpose,← flat_compl]
  exact test _ (mem_compl.mpr he)

theorem scaled_cross {P Q R T : M K} (h : P.det * Q.det = 1) (e : R.det * T.det = 1)
    (hp : detPolar P R = detPolar (P.det • Q) (R.det • T)) :
    (P ⊗ₖ Q - R ⊗ₖ T).rank ≤ 2 := by
  obtain ⟨pa,qa⟩ := mul_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  obtain ⟨_,ta⟩ := mul_ne_zero_iff.mp (e.trans_ne one_ne_zero)
  apply det_relation_reverse pa qa ta (h.trans e.symm)
  rw [h,one_mul,← detPolar_adjugate Q⁻¹ T⁻¹]
  simpa only [rescale h qa,rescale e ta,one_smul] using hp

theorem paired_B {P Q R T : M K} (h : P.det * Q.det = 1) (e : R.det * T.det = 1)
    (hp : detPolar P R = detPolar (P.det • Q) (R.det • T)) :
    ∀ J, (flat J (pair P Q - pair R T)).rank ≤ 2 := by
  apply basic_rank
  · rw [flat_sub]
    have hf := finrank_mono (mCols_sub_le (flat cut (pair P Q)) (flat cut (pair R T)))
    have he := finrank_sup_add_finrank_inf_eq (mCols (flat cut (pair P Q))) (mCols (flat cut (pair R T)))
    rw [finrank_mCols] at hf
    rw [finrank_mCols,finrank_mCols] at he
    have := pair_rank P Q
    have := pair_rank R T
    omega
  · have he : flat {0,2} (pair P Q - pair R T) =
        (P ⊗ₖ Q - R ⊗ₖ T).submatrix (fun w : Word shape => (w 0,w 2)) (fun w => (w 1,w 3)) := by
      ext i j; rfl
    rw [he]; exact (rank_submatrix_le _ _ _).trans (scaled_cross h e hp)
  · have he : flat {0,3} (pair P Q - pair R T) =
        (P ⊗ₖ Q.transpose - R ⊗ₖ T.transpose).submatrix
          (fun w : Word shape => (w 0,w 3)) (fun w => (w 1,w 2)) := by
      ext i j; rfl
    rw [he]
    apply (rank_submatrix_le _ _ _).trans
    apply scaled_cross (by rwa [det_transpose]) (by rwa [det_transpose])
    rw [← transpose_smul,← transpose_smul,detPolar_transpose]
    exact hp

theorem four_active (S : Set (A K)) (hc : Candidate S) (hd : Detects S cut) :
    (active S).card = 4 := by
  have ns (I) : ¬ SingleSide S I := by
    rintro ⟨i,_,_,he⟩
    have t : 3 ≤ 2 := he.trans (legDim_le _ _)
    omega
  rcases exceptional hc.1 hc.2.1 hd hc.2.2 with ⟨l,-⟩|⟨l,-⟩|⟨-,r⟩|⟨l,r⟩
  · exact (ns _ l).elim
  · exact (ns _ l).elim
  · exact (ns _ r).elim
  rw [active_card S cut,l.size,r.size]

theorem paired_candidate {σ : Type} {U : Set σ} (P Q : σ → M K)
    (h : ∀ x ∈ U, (P x).det * (Q x).det = 1)
    (hp : ∀ x ∈ U, ∀ y ∈ U,
      detPolar (P x) (P y) = detPolar ((P x).det • Q x) ((P y).det • Q y))
    (hi : Irred id ((fun x => pair (P x) (Q x)) '' U))
    (hd : Detects ((fun x => pair (P x) (Q x)) '' U) cut) :
    Candidate ((fun x => pair (P x) (Q x)) '' U) := by
  refine ⟨hi,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact paired_B (h x hx) (h y hy) (hp x hx y hy)
  rintro ⟨D,hD⟩
  have e : D = 0 := by
    apply flat_injective cut
    apply matrixCenter_unique hd.image
    · rintro _ ⟨x,hx,rfl⟩;exact hD x hx _
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [show flat cut (0 : A K) = 0 from rfl,sub_zero]
      exact pair_rank _ _
  subst D
  obtain ⟨_,⟨x,hx,rfl⟩⟩ := hi.nonempty
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp ((h _ hx).trans_ne one_ne_zero)
  exact pair_nonsimple hp hq (by simpa using hD _ ⟨x,hx,rfl⟩)

def spike (i j k l : Fin 2) : A K := fun w =>
  if w 0 = i ∧ w 1 = j ∧ w 2 = k ∧ w 3 = l then 1 else 0

theorem detect_minor {S : Set (A K)} {z : A K} (hz : z ∈ diffSpan K S)
    (r c : Fin 3 → Word shape) (e : (flat cut z).submatrix r c = 1) : Detects S cut := by
  refine ⟨z,hz,?_⟩
  have h := rank_submatrix_le (flat cut z) r c
  rw [e,rank_one,Fintype.card_fin] at h
  exact h

theorem cell_eq (w : Word shape) : w = cell (w 0) (w 1) (w 2) (w 3) := by
  funext i;fin_cases i <;> rfl

end FourChart
end IrreducibleTensorCenters
