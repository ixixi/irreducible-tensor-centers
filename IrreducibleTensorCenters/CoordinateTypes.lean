module

public import IrreducibleTensorCenters.ProductBlock
public import IrreducibleTensorCenters.Extremal
public import IrreducibleTensorCenters.RigidIdentities

/-! # Affine equality in ambient coordinates -/
@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset Two FourChart
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)}

/-- The four families in the equality theorem, including all ties. -/
def CoordinateTypes (S : Set (Arr n K)) : Prop :=
  (affineCap n = 1 + ∑ i, (n i - 1) ∧ IsTangent (diffSpan K S)) ∨
  (affineCap n = 4 * univ.sup n ∧ ∃ C : ProductFrame n K, ∃ D,
    C.contains S D ∧ diffSpan K S = C.block.range ∧ C.witness S D) ∨
  (affineCap n = 9 ∧ finrank K (diffSpan K S) = 9 ∧
    ∃ (e : Fin 4 ↪ ι) (L : (i : ι) → Matrix (Fin (n i)) (Fin 2) K) (D : Arr n K),
      (∀ i ∈ Set.range e, LinearIndependent K (L i).col) ∧
      (∀ i ∉ Set.range e, (L i).col 0 ≠ 0) ∧
      S ⊆ (fun x => insertAxes e L x - D) '' model K) ∨
  (affineCap n = 8 ∧ diffSpan K S = ⊤ ∧ ¬ ∃ D, IsCenter S D)

theorem extremal_coordinate_types [Infinite K] (hd : 3 ≤ Fintype.card ι) (hn : ∀ i, 2 ≤ n i)
    (hi : Irred id S) :
    (Candidate S ∧ finrank K (diffSpan K S) = affineCap n) ↔ CoordinateTypes S := by
  have iff := extremal_affine_types hd hn hi
  constructor
  · intro h
    rcases iff.mp h with t|⟨cap,p⟩|⟨cap,f,nine⟩|b
    · exact .inl t
    · exact .inr (.inl ⟨cap,placed_product_span_iff.mp p.placed⟩)
    · obtain ⟨I,l,r,_,_,_,_,_,_,hs⟩ := f
      have det : HighRank S := ⟨I,Grid.four_detects hs nine⟩
      have e : (active S).card = 4 := by rw [active_card S I,l.size,r.size]
      exact .inr (.inr (.inl ⟨cap,nine,four_reconstruct h.1 det e (by omega)⟩))
    · exact .inr (.inr (.inr b))
  · rintro (t|⟨cap,p⟩|⟨cap,nine,e,L,D,hl,hv,hs⟩|b)
    · exact iff.mpr (.inl t)
    · obtain ⟨hh,C,D,hs,hw⟩ := placed_product_span_iff.mpr p
      exact ⟨⟨hi,(C.full_properties hs hh).1,C.no_center hs hh hw⟩,hh.trans cap.symm⟩
    · have h := transformed_converse e L D hl hv hs nine
      exact ⟨⟨hi,h.1,h.2.1⟩,nine.trans cap.symm⟩
    · exact iff.mpr (.inr (.inr (.inr b)))

end IrreducibleTensorCenters
