module

public import IrreducibleTensorCenters.MatrixBorder
public import IrreducibleTensorCenters.MatrixUnique

/-! # Irreducible matrix families with pairwise rank distance at most two -/

@[expose] public section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {K m n A σ : Type} [Field K] [Fintype m] [Fintype n]

section PolyFamily

variable {coord : A → σ → K} {S : Set A} {P : A → Matrix m n K}

/-- The left support is the larger one. A zero member fixes the translate. -/
theorem center_or_compression_left (hi : Irred coord S) (hp : PolyMat coord P)
    (hz : ∃ x ∈ S, P x = 0)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (P x - P y).rank ≤ 2)
    (hl : ColDimGe P S 4) (hr : ColDimGe (fun x => (P x).transpose) S 3) :
    (∃ D, ∀ x ∈ S, (P x - D).rank ≤ 1) ∨
    ∃ (a : m → K) (b : n → K), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ x ∈ S, P x ∈ colBlock (K ∙ a) ⊔ rowBlock (K ∙ b) := by
  have hb : ∀ x ∈ S, (P x).rank ≤ 2 := by
    obtain ⟨y,hy,hy'⟩ := hz
    intro x hx
    simpa [hy'] using hd x hx y hy
  by_cases he : ∃ x ∈ S, (P x).rank = 2
  · obtain ⟨a,ha,b,hb',h⟩ := border_rank_two hi hp hz hb he hd hl hr
    by_cases ht : b (.inr ()) = 0
    · exact .inr ⟨a,dropLast b,ha,dropLast_nonzero hb' ht,
        fun x hx => compression_of_corner ha hb' (h x hx) ht⟩
    · exact .inl ⟨_,fun x hx => center_of_corner (h x hx) ht⟩
  · left
    refine ⟨0,fun x hx => ?_⟩
    have h2 := hb x hx
    have hn : (P x).rank ≠ 2 := fun h => he ⟨x,hx,h⟩
    rw [sub_zero]
    omega

theorem center_or_compression (hi : Irred coord S) (hp : PolyMat coord P)
    (hz : ∃ x ∈ S, P x = 0)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (P x - P y).rank ≤ 2)
    (hl : ColDimGe P S 3) (hr : ColDimGe (fun x => (P x).transpose) S 3)
    (h4 : ColDimGe P S 4 ∨ ColDimGe (fun x => (P x).transpose) S 4) :
    (∃ D, ∀ x ∈ S, (P x - D).rank ≤ 1) ∨
    ∃ (a : m → K) (b : n → K), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ x ∈ S, P x ∈ colBlock (K ∙ a) ⊔ rowBlock (K ∙ b) := by
  rcases h4 with h4|h4
  · exact center_or_compression_left hi hp hz hd h4 hr
  · have hz' : ∃ x ∈ S, (P x).transpose = 0 := by
      obtain ⟨x,hx,he⟩ := hz
      exact ⟨x,hx,by rw [he,transpose_zero]⟩
    have hd' (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
        ((P x).transpose - (P y).transpose).rank ≤ 2 := by
      rw [← transpose_sub,rank_transpose]
      exact hd _ hx _ hy
    rcases center_or_compression_left hi hp.transpose hz' hd' h4 hl with ⟨D,hD⟩|⟨b,a,hb,ha,h⟩
    · left
      refine ⟨D.transpose,fun x hx => ?_⟩
      rw [← rank_transpose,transpose_sub,transpose_transpose]
      exact hD _ hx
    · right
      refine ⟨a,b,ha,hb,fun x hx => ?_⟩
      obtain ⟨Y,hy,Z,hz,hx'⟩ := mem_sup.mp (h x hx)
      exact mem_sup.mpr ⟨Z.transpose,hz,Y.transpose,hy,by
        rw [add_comm,← transpose_add,hx',transpose_transpose]⟩

end PolyFamily

variable {S : Set (Matrix m n K)}

/-- The large-support dichotomy: one common center, or a single compression
space containing *all* affine directions. -/
theorem matrixCenter_or_compression (hi : MatrixIrred S)
    (hd : ∀ X ∈ S, ∀ Y ∈ S, (X - Y).rank ≤ 2)
    (hl : 3 ≤ finrank K (matrixLeft S)) (hr : 3 ≤ finrank K (matrixRight S))
    (h4 : 4 ≤ finrank K (matrixLeft S) ∨ 4 ≤ finrank K (matrixRight S)) :
    (∃ D, ∀ X ∈ S, (X - D).rank ≤ 1) ∨
    ∃ (a : m → K) (b : n → K), a ≠ 0 ∧ b ≠ 0 ∧
      diffSpan K S ≤ colBlock (K ∙ a) ⊔ rowBlock (K ∙ b) := by
  unfold MatrixIrred at hi
  obtain ⟨X₀,h₀⟩ := hi.nonempty
  let P := fun X : Matrix m n K => X - X₀
  have hp : PolyMat (fun X : Matrix m n K => fun ij : m × n => X ij.1 ij.2) P :=
    fun i j => (PolyFn.var (i,j)).sub (.const (X₀ i j))
  have hz : ∃ X ∈ S, P X = 0 := ⟨X₀,h₀,sub_self _⟩
  have hd' (X) (hx : X ∈ S) (Y) (hy : Y ∈ S) : (P X - P Y).rank ≤ 2 := by
    unfold P
    rw [sub_sub_sub_cancel_right]
    exact hd _ hx _ hy
  have hl' {k : ℕ} (h : k ≤ finrank K (matrixLeft S)) : ColDimGe P S k := by
    intro T hT
    exact h.trans (finrank_mono (matrixLeft_le
      (diffSpan_le_of_shift (D := X₀) fun X hx => mem_colBlock.mpr (hT X hx))))
  have hr' {k : ℕ} (h : k ≤ finrank K (matrixRight S)) :
      ColDimGe (fun x => (P x).transpose) S k := by
    intro T hT
    exact h.trans (finrank_mono (matrixRight_le
      (diffSpan_le_of_shift (D := X₀) fun X hx => mem_rowBlock.mpr (hT X hx))))
  rcases center_or_compression hi hp hz hd' (hl' hl) (hr' hr) (h4.imp hl' hr') with
    ⟨D,hD⟩|⟨a,b,ha,hb,h⟩
  · exact .inl ⟨X₀ + D,fun X hx => by rw [← sub_sub]; exact hD X hx⟩
  · exact .inr ⟨a,b,ha,hb,diffSpan_le_of_shift h⟩

theorem rank_le_of_lines {X : Matrix m n K} {a : m → K} {b : n → K}
    (h : X ∈ colBlock (K ∙ a) ⊔ rowBlock (K ∙ b)) : X.rank ≤ 2 := by
  have line {p : Type} (v : p → K) : finrank K (K ∙ v) ≤ 1 := by
    by_cases h : v = 0
    · rw [h,span_singleton_eq_bot.mpr rfl]; simp
    · exact (finrank_span_singleton h).le
  exact (rank_le_of_compression h).trans (Nat.add_le_add (line a) (line b))

/-- In a high-rank cut without a center both total supports must have dimension three. -/
theorem matrixCenter_or_small (hi : MatrixIrred S)
    (hd : ∀ X ∈ S, ∀ Y ∈ S, (X - Y).rank ≤ 2)
    (h : ∃ Z ∈ diffSpan K S, 3 ≤ Z.rank) :
    (∃ D, ∀ X ∈ S, (X - D).rank ≤ 1) ∨
    (finrank K (matrixLeft S) = 3 ∧ finrank K (matrixRight S) = 3) := by
  obtain ⟨Z,hZ,hz⟩ := h
  have hl : 3 ≤ finrank K (matrixLeft S) := hz.trans (rank_le_of_colBlock
    (show Z ∈ colBlock (matrixLeft S) from fun j => subset_span ⟨Z,hZ,j,rfl⟩))
  have hr : 3 ≤ finrank K (matrixRight S) := hz.trans (rank_le_of_rowBlock
    (show Z ∈ rowBlock (matrixRight S) from fun i => subset_span ⟨Z,hZ,i,rfl⟩))
  by_cases h4 : 4 ≤ finrank K (matrixLeft S) ∨ 4 ≤ finrank K (matrixRight S)
  · rcases matrixCenter_or_compression hi hd hl hr h4 with hc|⟨a,b,_,_,hab⟩
    · exact .inl hc
    · have := rank_le_of_lines (hab hZ)
      omega
  · right
    omega

end IrreducibleTensorCenters
end
