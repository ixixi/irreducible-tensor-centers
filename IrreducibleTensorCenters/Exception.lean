module

public import IrreducibleTensorCenters.MatrixNoCenter
public import IrreducibleTensorCenters.MatrixSimple

/-! # Exceptional effective formats and the common center theorem -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι} {D : Arr n K}

/-- In the absence of a matrix center each side has total dimension three. -/
theorem no_cut_case (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hn : ¬ ∃ D, TensorCutCenter S I D) :
    finrank K (cutSupport S I) = 3 ∧ (SingleSide S I ∨ DoubleSide S I) := by
  have hm := mt (cutCenter_iff I S).mp hn
  exact ⟨((matrixCenter_or_small (matrixIrred_flat hi I) (hb.flat_image I) hd.image).resolve_left hm).1,
    side_choice hd (noCenter_small_delete hi hb hd hm)⟩

theorem no_cut_compl (hn : ¬ ∃ D, TensorCutCenter S I D) :
    ¬ ∃ D, TensorCutCenter S Iᶜ D := by
  rintro ⟨D,hD⟩
  exact hn ⟨D,by simpa using hD.compl⟩

/-- If a detecting cut has a center while the tensor family does not,
at least one side consists of two binary legs. -/
theorem with_cut_case (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hc : TensorCutCenter S I D) (hn : ¬ IsCenter S D) :
    (SingleSide S I ∧ DoubleSide S Iᶜ) ∨
    (DoubleSide S I ∧ SingleSide S Iᶜ) ∨ (DoubleSide S I ∧ DoubleSide S Iᶜ) := by
  rcases side_choice hd (centered_small_delete hi hb hd hc hn) with hl|hl <;>
    rcases side_choice hd.compl (centered_small_delete hi hb hd.compl hc.compl hn) with hr|hr
  · exact (hn (center_of_single_sides hd hc hl hr)).elim
  · exact .inl ⟨hl,hr⟩
  · exact .inr (.inl ⟨hl,hr⟩)
  · exact .inr (.inr ⟨hl,hr⟩)

/-- The effective dimension lists are (3,3), (2,2,n) with n at least
three, or (2,2,2,2), with either orientation allowed in the middle case. -/
def Exceptional (S : Set (Arr n K)) (I : Finset ι) : Prop :=
  (SingleSide S I ∧ SingleSide S Iᶜ ∧
    finrank K (cutSupport S I) = 3 ∧ finrank K (cutSupport S Iᶜ) = 3) ∨
  (SingleSide S I ∧ DoubleSide S Iᶜ) ∨
  (DoubleSide S I ∧ SingleSide S Iᶜ) ∨ (DoubleSide S I ∧ DoubleSide S Iᶜ)

theorem exceptional (hi : Irred id S) (hb : ConditionB S) (hd : Detects S I)
    (hn : ¬ ∃ D, IsCenter S D) : Exceptional S I := by
  by_cases h : ∃ D, TensorCutCenter S I D
  · obtain ⟨D,hD⟩ := h
    exact .inr (with_cut_case hi hb hd hD (fun e => hn ⟨D,e⟩))
  obtain ⟨l,hl⟩ := no_cut_case hi hb hd h
  obtain ⟨r,hr⟩ := no_cut_case hi hb hd.compl (no_cut_compl h)
  rcases hl with hl|hl <;> rcases hr with hr|hr
  · exact .inl ⟨hl,hr,l,r⟩
  · exact .inr (.inl ⟨hl,hr⟩)
  · exact .inr (.inr (.inl ⟨hl,hr⟩))
  · exact .inr (.inr (.inr ⟨hl,hr⟩))

theorem Exceptional.card_le (h : Exceptional S I) : (active S).card ≤ 4 := by
  rw [active_card S I]
  rcases h with ⟨l,r,-⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> rw [l.size,r.size] <;> decide

/-- A unique common center exists as soon as five legs are active and
some direction has rank at least three across some cut. -/
theorem common_center (hi : Irred id S) (hb : ConditionB S)
    (h : HighRank S) (he : 5 ≤ (active S).card) : ∃! D, IsCenter S D := by
  have hex : ∃ D, IsCenter S D := by
    by_contra hn
    obtain ⟨I,hd⟩ := h
    exact (by decide : ¬ (5:ℕ) ≤ 4) (he.trans (exceptional hi hb hd hn).card_le)
  obtain ⟨D,hD⟩ := hex
  exact ⟨D,hD,fun _ hE => center_unique h hE hD⟩

end IrreducibleTensorCenters
