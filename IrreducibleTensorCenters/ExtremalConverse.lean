module

public import IrreducibleTensorCenters.ExtremalSupport

/-! # Arbitrary spanning subfamilies in a product block -/
@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset Two Function
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {D : Arr n K}

namespace ProductFrame
variable (C : ProductFrame n K)

theorem matrix_rank (P : M K) :
    (C.A * P * C.B.transpose).rank = P.rank := by
  have full {r : ℕ} (L : Matrix (Fin r) (Fin 2) K) (h : LinearIndependent K L.col) :
      L.rank = 2 := by
    rw [rank,LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_iff.mpr h),
      finrank_pi,Fintype.card_fin]
  have a := rank_mul_ge C.A P
  have b := rank_mul_ge (C.A * P) C.B.transpose
  rw [full _ C.ha,Fintype.card_fin] at a
  rw [rank_transpose,full _ C.hb,Fintype.card_fin] at b
  exact le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) (by omega)

theorem nonzero_word {u : Fin (n C.i) → K} (hu : u ≠ 0) :
    ∃ b : Word n, u (b C.i) * C.fixed b ≠ 0 := by
  classical
  have hj := Function.ne_iff.mp (C.ha.ne_zero (0 : Fin 2))
  have hk := Function.ne_iff.mp (C.hb.ne_zero (0 : Fin 2))
  have e (t : ι) : ∃ a : Fin (n t),
      (t ∉ ({C.i,C.j,C.k} : Finset ι) → C.v t a ≠ 0) := by
    by_cases ht : t ∈ ({C.i,C.j,C.k} : Finset ι)
    · simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact ⟨(Function.ne_iff.mp hu).choose,by simp⟩
      · exact ⟨hj.choose,by simp⟩
      · exact ⟨hk.choose,by simp⟩
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (C.hv t ht)
    exact ⟨a,fun _ => ha⟩
  choose z hz using e
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hu
  refine ⟨update z C.i a,mul_ne_zero (by rw [update_self];exact ha) ?_⟩
  apply prod_ne_zero_iff.mpr
  intro t ht
  have ne : t ≠ C.i := by
    intro h
    exact mem_compl.mp ht (by simp [h])
  rw [update_of_ne ne]
  exact hz _ (mem_compl.mp ht)

/-- Rank on the first binary axis for arbitrary independent column pairs. -/
theorem point_rank {u : Fin (n C.i) → K} (hu : u ≠ 0) (P : M K) :
    (flat {C.j} (C.point u P)).rank = P.rank := by
  classical
  let X := C.A * P * C.B.transpose
  have e (y z : Word n) :
      flat {C.j} (C.point u P) y z = u (z C.i) * C.fixed z * X (y C.j) (z C.k) := by
    rw [flat_apply,point,C.fixed_splice _ _ (by simp)]
    simp [splice,X,C.ij,C.jk.symm]
  rw [← C.matrix_rank P]
  apply le_antisymm
  · have he : flat {C.j} (C.point u P) =
        X.submatrix (fun y : Word n => y C.j) (fun z : Word n => z C.k) *
          diagonal (fun z => u (z C.i) * C.fixed z) := by
      ext y z; rw [e,mul_diagonal,submatrix_apply,mul_comm]
    rw [he]
    exact (rank_mul_le_left _ _).trans (rank_submatrix_le _ _ _)
  obtain ⟨b,hb⟩ := C.nonzero_word hu
  let a := fun t => update b C.j t
  let c := fun t => update b C.k t
  have he : (flat {C.j} (C.point u P)).submatrix a c = (u (b C.i) * C.fixed b) • X := by
    ext y z
    have ef : C.fixed (c z) = C.fixed b := by
      apply prod_congr rfl
      intro t ht
      have ne : t ≠ C.k := by
        intro h
        exact mem_compl.mp ht (by simp [h])
      simp [c,ne]
    rw [submatrix_apply,e,ef]
    simp [a,c,C.ik]
  have h := (flat {C.j} (C.point u P)).rank_submatrix_le a c
  rwa [he,rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero hb)] at h

/-- A three-by-three identity block provides the witness. This also
identifies the unique matrix center without assuming a tensor center. -/
theorem full_properties (hs : C.contains S D)
    (hh : finrank K (diffSpan K S) = 4 * univ.sup n) :
    ConditionB S ∧
    (∃ x ∈ diffSpan K S, (flat {C.i} x).rank = 3) ∧
    (∀ Z, (∀ x ∈ S, (flat {C.i} (x-D) - Z).rank ≤ 1) ↔ Z = 0) := by
  have p := C.shape hs hh
  have hc := C.split hs
  refine ⟨?_,p.rank_three hh,p.matrix_unique hh hc⟩
  intro x hx y hy J
  refine p.rank_bound (sub_mem_diffSpan K hx hy) ?_ J
  rw [← sub_sub_sub_cancel_right x y D,flat_sub,← finrank_mCols]
  apply (finrank_mono (mCols_sub_le _ _)).trans
  have t := finrank_sup_add_finrank_inf_eq (mCols (flat {C.i} (x-D))) (mCols (flat {C.i} (y-D)))
  rw [finrank_mCols,finrank_mCols] at t
  have := hc x hx
  have := hc y hy
  omega

theorem not_center (hw : C.witness S D) : ¬ IsCenter S D := by
  obtain ⟨x,hx,u,P,e,hu,hp⟩ := hw
  intro hd
  have h := hd x hx {C.j}
  rw [e,C.point_rank hu,rank_of_det_ne_zero hp,Fintype.card_fin] at h
  omega

theorem no_center (hs : C.contains S D) (hh : finrank K (diffSpan K S) = 4 * univ.sup n)
    (hw : C.witness S D) : ¬∃ E, IsCenter S E := by
  rintro ⟨E,he⟩
  have e := (C.full_properties hs hh).2.2 (flat {C.i} (E-D))
  have eq : flat {C.i} (E-D) = 0 := e.mp fun x hx => by
    rw [← flat_sub,sub_sub_sub_cancel_right]
    exact he x hx _
  have hz : E = D := sub_eq_zero.mp (flat_injective {C.i} eq)
  exact C.not_center hw (hz ▸ he)

end ProductFrame

theorem placed_product_iff : PlacedProduct S ↔ IsProductExtremal S := by
  refine ⟨?_,IsProductExtremal.placed⟩
  rintro ⟨hh,C,D,hs,hw⟩
  have p := C.shape hs hh
  have h := C.split hs
  exact ⟨C.i,p,hh,D,h,fun _ hx => residual_in_box (p.detection hh) h hx,C.not_center hw⟩

end IrreducibleTensorCenters
