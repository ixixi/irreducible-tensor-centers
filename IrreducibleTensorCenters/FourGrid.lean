module

public import IrreducibleTensorCenters.Centered
public import IrreducibleTensorCenters.AffineNine

/-! # Restriction to four effective coordinates -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset Two

variable {ι K : Type} [Field K] {m p q r : Type}

def Samples (U : Submodule K (m → K)) (a : p → m) : Prop :=
  ∀ u ∈ U, (∀ i, u (a i) = 0) → u = 0

theorem samples_two [Fintype m] (U : Submodule K (m → K)) (h : finrank K U = 2) :
    ∃ a : Fin 2 → m, Samples U a := by
  rw [← h]
  exact separating_rows U

theorem Samples.rank_rows [Fintype p] {U : Submodule K (m → K)} {a : q → m}
    (ha : Samples U a) {M : Matrix m p K} (hM : mCols M ≤ U) :
    (M.submatrix a id).rank = M.rank := by
  have e : (M.submatrix a id).mulVecLin.ker = M.mulVecLin.ker := by
    ext c
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro he
      apply ha
      · apply hM
        rw [mCols,← range_mulVecLin]
        exact ⟨c,rfl⟩
      · exact fun i => congrFun he i
    · exact fun he => funext (fun i => congrFun he (a i))
  have h := (M.submatrix a id).mulVecLin.finrank_range_add_finrank_ker
  rw [e] at h
  exact Nat.add_right_cancel (h.trans M.mulVecLin.finrank_range_add_finrank_ker.symm)

theorem rank_sample [Fintype m] [Fintype p] [Fintype q] [Fintype r]
    {U : Submodule K (m → K)} {V : Submodule K (p → K)} {a : q → m} {b : r → p}
    (ha : Samples U a) (hb : Samples V b) {M : Matrix m p K}
    (hc : mCols M ≤ U) (hr : mCols M.transpose ≤ V) :
    (M.submatrix a b).rank = M.rank := by
  have e : mCols (M.submatrix a id).transpose ≤ V :=
    mCols_le.mpr fun j => mCols_le.mp hr (a j)
  rw [← ha.rank_rows hc,← (M.submatrix a id).rank_transpose,← hb.rank_rows e]
  exact (M.submatrix a b).rank_transpose.symm

variable [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {D : Arr n K}

/-- Two sampling coordinates in each of the two effective factors on one side. -/
structure Grid (S : Set (Arr n K)) (I : Finset ι) where
  i : ι
  hi : i ∈ I ∩ active S
  rest : finrank K (cutSupport S (I.erase i)) = 2
  r : Fin 2 → Word n
  s : Fin 2 → Word n
  row : Samples (cutSupport S {i}) r
  col : Samples (cutSupport S (I.erase i)) s

theorem DoubleSide.grid (h : DoubleSide S I) : Nonempty (Grid S I) := by
  obtain ⟨i,j,ne,he,hi,hj⟩ := h
  have er : finrank K (cutSupport S (I.erase i)) = 2 := by
    rw [cutSupport_active_eq]
    have e : I.erase i ∩ active S = {j} := by
      ext a
      simp only [mem_inter,mem_erase,and_assoc]
      rw [← mem_inter,he]
      by_cases hh : a = i
      · subst a; simp [ne]
      · simp [hh]
    rw [e]
    exact hj
  obtain ⟨r,hr⟩ := samples_two _ hi
  obtain ⟨s,hs⟩ := samples_two _ er
  exact ⟨⟨i, by rw [he]; simp, er,r,s,hr,hs⟩⟩

namespace Grid

variable (g : Grid S I)

def pick (g : Grid S I) (t : Ix) : Word n := splice {g.i} (g.r t.1) (g.s t.2)

def read (g : Grid S I) (v : Arr n K) : M K := (flat {g.i} v).submatrix g.r g.s

theorem rank_read {u : Arr n K} (hu : u ∈ cutSupport S I) :
    (g.read u).rank = (flat {g.i} u).rank := by
  apply rank_sample g.row g.col
  · exact mCols_le.mpr (fun b => slice_mem_cutSupport
      (singleton_subset_iff.mpr (mem_inter.mp g.hi).1) hu b)
  · apply mCols_le.mpr
    intro a
    have eq : (flat {g.i} u).transpose.col a = slice (I.erase g.i) a u := by
      funext b
      change u (splice {g.i} a b) = u (splice (I.erase g.i) b a)
      rw [← cutSupport_const hu (splice {g.i} a b) a]
      congr 1
      funext j
      by_cases hj : j = g.i
      · subst j; simp [splice, (mem_inter.mp g.hi).1]
      · by_cases h : j ∈ I <;> simp [splice,hj,h]
    rw [eq]
    exact slice_mem_cutSupport (erase_subset _ _) hu _

theorem samples (g : Grid S I) : Samples (cutSupport S I) g.pick := by
  intro u hu hz
  have h0 : g.read u = 0 := Matrix.ext fun i j => hz (i,j)
  by_contra hne
  have t := rank_pos_flat {g.i} hne
  rw [← g.rank_read hu,h0,rank_zero] at t
  omega

theorem rank_slice (hd : Detects S I) (hc : TensorCutCenter S I D)
    {x : Arr n K} (hx : x ∈ S) (b : Word n) (hb : slice I b (x-D) ≠ 0) :
    (g.read (slice I b (x-D))).rank = (flat {g.i} (x-D)).rank := by
  let v := slice I b (x-D)
  have mem : v ∈ mCols (flat I (x-D)) := col_mem_mCols _ _
  have he : K ∙ v = mCols (flat I (x-D)) :=
    eq_of_le_of_finrank_le (by rw [span_singleton_le_iff_mem]; exact mem)
      (by rw [finrank_span_singleton hb,finrank_mCols]; exact hc x hx)
  have s := singleton_subset_iff.mpr (mem_inter.mp g.hi).1
  have hcol : mCols (flat {g.i} v) = mCols (flat {g.i} (x-D)) := by
    apply le_antisymm
    · exact mCols_le.mpr (fun c => slice_mem_cols s mem c)
    · rw [mCols_le]
      intro c
      have hcc := col_mem_mCols (flat I (x-D)) c
      rw [← he,mem_span_singleton] at hcc
      obtain ⟨r,hr⟩ := hcc
      have e : (flat {g.i} (x-D)).col c = r • (flat {g.i} v).col c := by
        change slice {g.i} c (x-D) = r • slice {g.i} c v
        rw [← map_smul,hr]
        change _ = slice {g.i} c (slice I c (x-D))
        rw [slice_slice s,splice_self]
      rw [e]
      exact smul_mem _ r (col_mem_mCols _ _)
  rw [g.rank_read (residual_le_support hd hc (Finset.Subset.refl I) hx mem)]
  exact (finrank_mCols _).symm.trans ((congrArg (fun V : Submodule K (Arr n K) => finrank K V)
    hcol).trans (finrank_mCols _))

theorem witness (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hn : ¬ IsCenter S D) (g : Grid S I) :
    ∃ b, ∃ x ∈ S, (g.read (slice I b (x-D))).det ≠ 0 := by
  obtain ⟨x,hx,hr⟩ := witness_leg hi hb hd hc hn g.hi g.rest.ge
  obtain ⟨b,hb⟩ : ∃ b, slice I b (x-D) ≠ 0 := by
    by_contra! hh
    have hz : x-D = 0 := funext fun b => by
      simpa only [slice_apply,splice_self] using congrFun (hh b) b
    rw [hz,show flat {g.i} (0 : Arr n K) = 0 from rfl,rank_zero] at hr
    omega
  refine ⟨b,x,hx,?_⟩
  refine ((Matrix.isUnit_iff_isUnit_det _).mp ?_).ne_zero
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  exact le_antisymm (Matrix.rank_le_card_width _) (by rw [g.rank_slice hd hc hx b hb,Fintype.card_fin]; exact hr)

end Grid

end IrreducibleTensorCenters
