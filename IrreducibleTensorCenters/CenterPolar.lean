module

public import IrreducibleTensorCenters.CenterFrame
import Mathlib.Tactic.LinearCombination

/-! # Recovering a center from one singleton cut -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset
variable {m n K : Type} [Field K]

def minorTwo (M : Matrix m n K) (i j : m) (b c : n) :=
  M i b * M j c - M i c * M j b

def minorPolar (M Y : Matrix m n K) (i j : m) (b c : n) :=
  M i b * Y j c + Y i b * M j c - M i c * Y j b - Y i c * M j b

theorem minorTwo_zero [Fintype m] [Fintype n] {X : Matrix m n K} :
    X.rank ≤ 1 ↔ ∀ i j b c, minorTwo X i j b c = 0 := by
  rw [rank_le_iff_minors]
  constructor
  · intro h i j b c
    have t := h ![i,j] ![b,c]
    rw [det_fin_two] at t
    exact t
  · intro h i j
    rw [det_fin_two]
    exact h _ _ _ _

/-- Modulo the column space of M the polarized equations imply
M(i,c)Y(·,b) = M(i,b)Y(·,c). A nonzero two-by-two minor kills all columns. -/
theorem minor_polar_support [Fintype m] [Fintype n] {M Y : Matrix m n K}
    (hr : 2 ≤ M.rank) (h : ∀ i j b c, minorPolar M Y i j b c = 0) :
    mCols Y ≤ mCols M := by
  have e (i b c) : M i c • Y.col b - M i b • Y.col c ∈ mCols M := by
    have he : M i c • Y.col b - M i b • Y.col c =
        Y i b • M.col c - Y i c • M.col b := by
      funext j
      simp only [Pi.sub_apply,Pi.smul_apply,Matrix.col,transpose_apply,smul_eq_mul]
      have t := h i j b c
      unfold minorPolar at t
      linear_combination -t
    rw [he]
    exact sub_mem ((mCols M).smul_mem _ (col_mem_mCols _ _))
      ((mCols M).smul_mem _ (col_mem_mCols _ _))
  obtain ⟨r,s,c,d,ne⟩ : ∃ r s c d, minorTwo M r s c d ≠ 0 := by
    by_contra! hn
    exact (not_lt_of_ge (minorTwo_zero.mpr hn)) hr
  have hc : Y.col c ∈ mCols M := by
    apply ((mCols M).smul_mem_iff ne).mp
    have eq : minorTwo M r s c d • Y.col c =
        M r c • (M s d • Y.col c - M s c • Y.col d) -
        M s c • (M r d • Y.col c - M r c • Y.col d) := by
      funext i
      simp only [minorTwo,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact sub_mem ((mCols M).smul_mem _ (e _ _ _)) ((mCols M).smul_mem _ (e _ _ _))
  obtain ⟨i,hi⟩ : ∃ i, M i c ≠ 0 := by
    by_contra! hn
    exact ne (by simp [minorTwo,hn])
  apply mCols_le.mpr
  intro j
  apply ((mCols M).smul_mem_iff hi).mp
  exact (sub_mem_iff_left _ ((mCols M).smul_mem (M i j) hc)).mp (e i j c)

theorem minor_polar_both [Fintype m] [Fintype n] {M Y : Matrix m n K}
    (hr : 2 ≤ M.rank) (h : ∀ i j b c, minorPolar M Y i j b c = 0) :
    mCols Y ≤ mCols M ∧ mCols Y.transpose ≤ mCols M.transpose := by
  refine ⟨minor_polar_support hr h,minor_polar_support (by rw [rank_transpose]; exact hr) ?_⟩
  intro i j b c
  have e := h b c i j
  unfold minorPolar at *
  simp only [transpose_apply]
  linear_combination e

section Test
variable {ι : Type} {d : ι → ℕ} [DecidableEq ι] [Fintype ι]
variable {x y z D E : Arr d K} {S : Set (Arr d K)} {I : Finset ι}

/-- The linear equations in D contributed by a pair. -/
def PolarPair (I : Finset ι) (x y D : Arr d K) : Prop :=
  ∀ i j b c, minorPolar (flat I (x-y)) (flat I D) i j b c =
    minorTwo (flat I x) i j b c - minorTwo (flat I y) i j b c

omit [Fintype ι] in
theorem polar_iff : PolarPair I x y D ↔ ∀ i j b c,
    minorTwo (flat I (x-D)) i j b c = minorTwo (flat I (y-D)) i j b c := by
  unfold PolarPair
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun b =>
    forall_congr' fun c => ?_
  simp only [minorPolar,minorTwo,flat_sub,Matrix.sub_apply]
  constructor <;> intro h <;> linear_combination -h

omit [Fintype ι] in
theorem PolarPair.chain (h : PolarPair I x z D) (g : PolarPair I y z D) :
    PolarPair I x y D := by
  exact polar_iff.mpr fun i j b c =>
    (polar_iff.mp h i j b c).trans (polar_iff.mp g i j b c).symm

theorem PolarPair.center (hd : IsCenter S D) (hx : x ∈ S) (hy : y ∈ S) (I : Finset ι) :
    PolarPair I x y D :=
  polar_iff.mpr fun _ _ _ _ =>
    (minorTwo_zero.mp (hd _ hx I) _ _ _ _).trans (minorTwo_zero.mp (hd _ hy I) _ _ _ _).symm

theorem PolarPair.sub_support (h : PolarPair I x y D) (g : PolarPair I x y E)
    (hr : 2 ≤ (flat I (x-y)).rank) : mCols (flat Iᶜ (D-E)) ≤ mCols (flat Iᶜ (x-y)) := by
  rw [flat_compl,flat_compl]
  refine (minor_polar_both hr ?_).2
  intro i j b c
  have e := (h i j b c).trans (g i j b c).symm
  unfold minorPolar at *
  rw [flat_sub I D E]
  simp only [Matrix.sub_apply]
  linear_combination e

/-- A full row frame on the opposite side and three distinct column
lines suffice to make the two linear equations unique. -/
theorem triple_kernel_zero (hd : IsCenter S D) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (ht : FreeThree Iᶜ (x-D) (y-D) (z-D))
    (hp : Spread I (x-D) (y-D)) (hq : Spread I (x-D) (z-D))
    (hr : Spread I (y-D) (z-D))
    (h : PolarPair I x z E) (g : PolarPair I y z E) : E = D := by
  have l := ht.lines (hd _ hx) (hd _ hy) (hd _ hz)
  have step (u v : Arr d K) (hu : u ∈ S) (hv : v ∈ S) (s : Spread I (u-D) (v-D))
      (q : PolarPair I u v E) (w : finrank K ↥(mCols (flat Iᶜ (u-D)) ⊔ mCols (flat Iᶜ (v-D))) = 2) :
      mCols (flat Iᶜ (E-D)) ≤ mCols (flat Iᶜ (u-D)) ⊔ mCols (flat Iᶜ (v-D)) := by
    have d := disjoint_cols_of_aug (hd _ hu I) (hd _ hv I) s
    have e := mCols_sub_eq_of_disjoint (J := Iᶜ) disjoint_compl_left d
    rw [sub_sub_sub_cancel_right] at e
    have rank : 2 ≤ (flat I (u-v)).rank := by
      rw [← e,finrank_mCols,flat_compl,rank_transpose] at w
      exact w.ge
    exact (q.sub_support (PolarPair.center hd hu hv I) rank).trans e.le
  have he := l.meet_zero (step x y hx hy hp (h.chain g) l.full.2.1)
    (step x z hx hz hq h l.rotate.rotate.swap.full.2.1)
    (step y z hy hz hr g l.rotate.full.2.1)
  apply sub_eq_zero.mp
  by_contra ne
  have e := rank_pos_flat Iᶜ ne
  rw [← finrank_mCols,he,finrank_bot] at e
  omega

theorem recover_single_cut (hi : Irred id S) (hd : IsCenter S D)
    (he : 3 ≤ (active S).card) :
    Generally tripleCoord (S ×ˢ S ×ˢ S) (fun p =>
      ∀ i ∈ active S, ∀ E, (PolarPair {i} p.1 p.2.2 E ∧ PolarPair {i} p.2.1 p.2.2 E) ↔ E = D) := by
  apply (generic_triple hd hi).imp
  intro p hp h i hi' E
  have hu : Wide S ({i} : Finset ι)ᶜ := by
    have a := active_card S {i}
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr hi'),card_singleton] at a
    exact Or.inl (by omega)
  obtain ⟨a,b,c⟩ := h.1 i hi'
  exact ⟨fun e => triple_kernel_zero hd hp.1 hp.2.1 hp.2.2 (h.2 _ hu)
    a b c e.1 e.2,fun e => e.symm ▸
      (show PolarPair {i} p.1 p.2.2 D ∧ PolarPair {i} p.2.1 p.2.2 D from
        ⟨PolarPair.center hd hp.1 hp.2.2 _,PolarPair.center hd hp.2.1 hp.2.2 _⟩)⟩

/-- Linear equations over the whole family, with the last point fixed. -/
def CenterEquations (S : Set (Arr d K)) (z D : Arr d K) : Prop :=
  ∀ x ∈ S, ∀ i, PolarPair {i} x z D

theorem equations_iff (hi : Irred id S) (hd : IsCenter S D)
    (he : 3 ≤ (active S).card) (z E : Arr d K) (hz : z ∈ S) :
    CenterEquations S z E ↔ E = D := by
  constructor
  · intro h
    obtain ⟨p,hp,ht⟩ := (recover_single_cut hi hd he).witness
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (active S).card by omega)
    exact (ht i hi E).mp ⟨(h _ hp.1 i).chain (h _ hp.2.2 i),
      (h _ hp.2.1 i).chain (h _ hp.2.2 i)⟩
  · rintro rfl x hx i
    exact PolarPair.center hd hx hz _

theorem center_unique_active (hi : Irred id S) (he : 3 ≤ (active S).card)
    (hd : IsCenter S D) (hg : IsCenter S E) : D = E := by
  obtain ⟨p,hp⟩ := hi.nonempty
  exact (equations_iff hi hg he p D hp).mp fun _ hx _ => PolarPair.center hd hx hp _

theorem center_of_equations (h : CenterEquations S z D) (t : IsSimple (z-D)) :
    IsCenter S D := by
  intro x hx
  apply simple_of_legs
  intro i
  apply minorTwo_zero.mpr
  intro r s b c
  exact (polar_iff.mp (h x hx i) r s b c).trans (minorTwo_zero.mp (t {i}) r s b c)

theorem center_linear_test (hi : Irred id S) (he : 3 ≤ (active S).card)
    (hz : z ∈ S) : (∃ D, IsCenter S D) ↔
    ∃ D, (∀ E, CenterEquations S z E ↔ E = D) ∧ IsSimple (z-D) := by
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨D,fun E => equations_iff hi hD he z E hz,hD _ hz⟩
  · rintro ⟨D,h,t⟩
    exact ⟨D,center_of_equations ((h D).mpr rfl) t⟩

end Test
end IrreducibleTensorCenters
