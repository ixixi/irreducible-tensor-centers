module

public import IrreducibleTensorCenters.ExtremalBlock
public import IrreducibleTensorCenters.FourGrid
public import IrreducibleTensorCenters.ModelRank

/-! # Coordinates and detection in the full three-factor support -/
@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset Two Function
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {i : ι}

/-- Separated evaluations on the large axis and the two binary axes. -/
structure ProductReading (S : Set (Arr n K)) (i : ι) where
  a : Fin (univ.sup n) → Word n
  row : Samples (cutSupport S {i}) a
  g : Grid S ({i} : Finset ι)ᶜ

theorem ProductShape.reading (p : ProductShape S i) : Nonempty (ProductReading S i) := by
  obtain ⟨g⟩ := p.2.2.grid
  have h : finrank K (cutSupport S {i}) = univ.sup n := p.2.1
  obtain ⟨a,ha⟩ : ∃ a : Fin (univ.sup n) → Word n, Samples (cutSupport S {i}) a := by
    rw [← h]
    exact separating_rows _
  exact ⟨a,ha,g⟩

theorem rank_three_matrix (K : Type) [Field K] {N : ℕ} (hn : 3 ≤ N) :
    ∃ Y : Matrix (Fin N) Ix K, Y.rank = 3 := by
  let r := Fin.castLEEmb hn
  let c := (Fin.castLEEmb (by decide : 3 ≤ Fintype.card Ix)).trans
    (Fintype.equivFin Ix).symm.toEmbedding
  let A : Matrix (Fin N) (Fin 3) K := Matrix.of fun a b => if a = r b then 1 else 0
  let B : Matrix (Fin 3) Ix K := Matrix.of fun a b => if b = c a then 1 else 0
  have e : (A*B).submatrix r c = 1 := by
    ext a b
    simp [A,B,mul_apply,r.injective.eq_iff,c.injective.eq_iff,one_apply]
  refine ⟨A*B,le_antisymm ((rank_iff_product _ _).mpr ⟨A,B,rfl⟩) ?_⟩
  have h := rank_submatrix_le (A*B) r c
  rwa [e,rank_one,Fintype.card_fin] at h

namespace ProductReading

variable (R : ProductReading S i)

def read : Arr n K →ₗ[K] Matrix (Fin (univ.sup n)) Ix K where
  toFun x := (flat {i} x).submatrix R.a R.g.pick
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem rank_read {x : Arr n K} (hx : x ∈ diffSpan K S) :
    (R.read x).rank = (flat {i} x).rank :=
  rank_sample R.row R.g.samples (mCols_le.mpr fun _ => slice_support hx _ _)
    (by rw [← flat_compl]; exact mCols_le.mpr fun _ => slice_support hx _ _)

def restrict : diffSpan K S →ₗ[K] Matrix (Fin (univ.sup n)) Ix K :=
  R.read.comp (diffSpan K S).subtype

theorem read_injective : Injective R.restrict := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  by_contra ne
  have h := rank_pos_flat {i} (show x.val ≠ 0 from ne)
  change R.read x.val = 0 at hx
  rw [← R.rank_read x.property,hx,rank_zero] at h
  omega

theorem read_bijective (hh : finrank K (diffSpan K S) = 4 * univ.sup n) :
    Bijective R.restrict := by
  refine ⟨R.read_injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    R.read_injective⟩
  simp [hh,finrank_matrix,Ix,Nat.mul_comm]

/-- The inverse lifts every block coordinate array into the actual tensor space. -/
def recover (hh : finrank K (diffSpan K S) = 4 * univ.sup n) :
    Matrix (Fin (univ.sup n)) Ix K ≃ₗ[K] diffSpan K S :=
  (LinearEquiv.ofBijective R.restrict (R.read_bijective hh)).symm

theorem read_recover (hh : finrank K (diffSpan K S) = 4 * univ.sup n) (Y) :
    R.read (R.recover hh Y) = Y :=
  (LinearEquiv.ofBijective R.restrict (R.read_bijective hh)).apply_symm_apply Y

theorem recover_read (hh : finrank K (diffSpan K S) = 4 * univ.sup n)
    {x : Arr n K} (hx : x ∈ diffSpan K S) : (R.recover hh (R.read x)).val = x :=
  congrArg Subtype.val ((R.recover hh).apply_symm_apply ⟨x,hx⟩)

end ProductReading

theorem ProductShape.support_dim (p : ProductShape S i)
    (hh : finrank K (diffSpan K S) = 4 * univ.sup n) :
    finrank K (cutSupport S {i}) = univ.sup n ∧
    finrank K (cutSupport S ({i} : Finset ι)ᶜ) = 4 := by
  have le := diffSpan_dim_le S {i}
  have b := p.2.2.dim
  have e : finrank K (cutSupport S {i}) = univ.sup n := p.2.1
  rw [hh,e,Nat.mul_comm (univ.sup n)] at le
  exact ⟨p.2.1, le_antisymm b (Nat.le_of_mul_le_mul_right
    le (by have := p.1; omega))⟩

/-- There is no center hypothesis here, nor any irreducibility hypothesis. -/
theorem ProductShape.rank_three (p : ProductShape S i)
    (hh : finrank K (diffSpan K S) = 4 * univ.sup n) :
    ∃ x ∈ diffSpan K S, (flat {i} x).rank = 3 := by
  obtain ⟨R⟩ := p.reading
  obtain ⟨Y,hY⟩ := rank_three_matrix K p.1
  refine ⟨_,(R.recover hh Y).property,?_⟩
  rw [← R.rank_read (R.recover hh Y).property,R.read_recover,hY]

theorem ProductShape.detection (p : ProductShape S i)
    (hh : finrank K (diffSpan K S) = 4 * univ.sup n) :
    Detects S {i} := by
  obtain ⟨x,hx,e⟩ := p.rank_three hh
  exact ⟨x,hx,e.ge⟩

theorem ProductShape.matrix_unique (p : ProductShape S i)
    (hh : finrank K (diffSpan K S) = 4 * univ.sup n) {D : Arr n K}
    (hc : TensorCutCenter S {i} D) :
    ∀ C, (∀ x ∈ S, (flat {i} (x-D) - C).rank ≤ 1) ↔ C = 0 := by
  intro C
  have h0 : ∀ x ∈ S, (flat {i} (x-D) - 0).rank ≤ 1 := fun x hx => by
    rw [sub_zero];exact hc x hx
  refine ⟨fun h => ?_,fun e => e.symm ▸ h0⟩
  have hd : Detects ((fun x => x-D) '' S) {i} := by
    unfold Detects
    rw [diffSpan_translate]
    exact p.detection hh
  apply matrixCenter_unique hd.image
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h x hx
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact h0 x hx

end IrreducibleTensorCenters
