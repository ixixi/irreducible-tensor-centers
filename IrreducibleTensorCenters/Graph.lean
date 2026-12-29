module

public import IrreducibleTensorCenters.Basic

/-! # The graph interpretation of a rank constraint -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Matrix LinearMap Submodule
variable {m n K : Type} [Field K] [Fintype n]

/-- Projection onto the common domain identifies the intersection of the
two graphs with the kernel of the difference. -/
def graph_intersection_equiv (X Y : Matrix m n K) :
    ↥(X.mulVecLin.graph ⊓ Y.mulVecLin.graph) ≃ₗ[K] ker (X-Y).mulVecLin where
  toFun p := ⟨p.val.1, by
    have hx := (mem_graph_iff X.mulVecLin p.val).mp p.property.1
    have hy := (mem_graph_iff Y.mulVecLin p.val).mp p.property.2
    rw [mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero]
    exact hx.symm.trans hy⟩
  invFun u := ⟨(u.val, X.mulVecLin u.val), by
    have hu := mem_ker.mp u.property
    rw [mulVecLin_apply, sub_mulVec, sub_eq_zero] at hu
    exact ⟨rfl,hu⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((mem_graph_iff X.mulVecLin p.val).mp p.property.1).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem graph_intersection_dim (X Y : Matrix m n K) :
    finrank K ↥(X.mulVecLin.graph ⊓ Y.mulVecLin.graph) + (X-Y).rank = Fintype.card n := by
  rw [(graph_intersection_equiv X Y).finrank_eq, Nat.add_comm, Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

/-- With projective dimension written as vector dimension minus one
(and the empty intersection assigned dimension minus one), this is the
pairwise incidence condition on the associated projective planes. -/
theorem graph_intersection_codim_two (X Y : Matrix m n K) :
    (X-Y).rank ≤ 2 ↔ (Fintype.card n : ℤ) - 1 - 2 ≤
      (finrank K ↥(X.mulVecLin.graph ⊓ Y.mulVecLin.graph) : ℤ) - 1 := by
  have h := graph_intersection_dim X Y
  omega

end IrreducibleTensorCenters
