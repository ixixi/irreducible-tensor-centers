module

public import IrreducibleTensorCenters.MatrixAugment

/-! # Interpreting the corner of a bordered matrix -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {K m n A σ : Type} [Field K]

def dropLast : (n ⊕ Unit → K) →ₗ[K] n → K :=
  LinearMap.funLeft K K Sum.inl

def flatRows (T : Submodule K (n ⊕ Unit → K)) : Submodule K (n → K) :=
  (T ⊓ LinearMap.ker (LinearMap.proj (Sum.inr ()))).map dropLast

theorem mem_flatRows {T : Submodule K (n ⊕ Unit → K)} {b : n ⊕ Unit → K}
    (hb : b ∈ T) (h : b (.inr ()) = 0) : dropLast b ∈ flatRows T :=
  ⟨b,⟨hb,h⟩,rfl⟩

theorem flatRows_dim [Fintype n] {T : Submodule K (n ⊕ Unit → K)}
    (ht : finrank K T ≤ 2)
    {c : n ⊕ Unit → K} (hc : c ∈ T) (hn : c (.inr ()) ≠ 0) :
    finrank K (flatRows T) ≤ 1 := by
  unfold flatRows
  apply (Submodule.finrank_map_le _ _).trans
  by_contra! hh
  have he := eq_of_le_of_finrank_le inf_le_left (ht.trans hh)
  exact hn (show c ∈ LinearMap.ker (LinearMap.proj (Sum.inr ())) from (he.ge hc).2)

/-- Subtract a fixed pivot row to clear the last column. -/
theorem clear_rows {a : m → K} {X : Matrix m n K} {T : Submodule K (n ⊕ Unit → K)}
    (ht : mCols (augment a X).transpose ≤ T)
    {c : n ⊕ Unit → K} (hc : c ∈ T) (hn : c (.inr ()) ≠ 0) :
    X - vecMulVec a ((c (.inr ()))⁻¹ • dropLast c) ∈ rowBlock (flatRows T) := by
  intro i
  let z := (augment a X).row i - (a i * (c (.inr ()))⁻¹) • c
  have hz : z ∈ T := T.sub_mem (ht (col_mem_mCols _ i)) (T.smul_mem _ hc)
  have h0 : z (.inr ()) = 0 := by
    change a i - (a i * (c (.inr ()))⁻¹) * c (.inr ()) = 0
    rw [mul_assoc,inv_mul_cancel₀ hn,mul_one,sub_self]
  have he : (X - vecMulVec a ((c (.inr ()))⁻¹ • dropLast c)).row i = dropLast z := by
    funext j
    change X i j - a i * ((c (.inr ()))⁻¹ * c (.inl j)) =
      X i j - a i * (c (.inr ()))⁻¹ * c (.inl j)
    rw [mul_assoc]
  rw [he]
  exact mem_flatRows hz h0

variable [Fintype m] [Fintype n]

/-- A nonzero corner is a uniform pivot, producing a common center. -/
theorem center_of_corner {a : m → K} {X : Matrix m n K} {b : n ⊕ Unit → K}
    (h : (augment b (augment a X).transpose).rank ≤ 2) (ht : b (.inr ()) ≠ 0) :
    (X - vecMulVec a ((b (.inr ()))⁻¹ • dropLast b)).rank ≤ 1 := by
  rw [← finrank_mCols,mCols_augment] at h
  have hb : b ∈ mCols (augment a X).transpose ⊔ K ∙ b :=
    Submodule.mem_sup_right (mem_span_singleton_self _)
  exact (rank_le_of_rowBlock (clear_rows le_sup_left hb ht)).trans (flatRows_dim h hb ht)

omit [Fintype m] [Fintype n] in
theorem dropLast_nonzero {b : n ⊕ Unit → K} (hb : b ≠ 0) (ht : b (.inr ()) = 0) :
    dropLast b ≠ 0 := by
  intro hh
  apply hb
  funext j
  rcases j with j|⟨⟩
  · exact congrFun hh j
  · exact ht

/-- With a zero corner the two borders give fixed left and right lines. -/
theorem compression_of_corner {a : m → K} (ha : a ≠ 0)
    {X : Matrix m n K} {b : n ⊕ Unit → K} (hb : b ≠ 0)
    (h : (augment b (augment a X).transpose).rank ≤ 2) (ht : b (.inr ()) = 0) :
    X ∈ colBlock (K ∙ a) ⊔ rowBlock (K ∙ dropLast b) := by
  rw [← finrank_mCols,mCols_augment] at h
  let T := mCols (augment a X).transpose ⊔ K ∙ b
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  let c := (augment a X).row i
  have hc : c ∈ T := Submodule.mem_sup_left (col_mem_mCols (augment a X).transpose i)
  have hn : c (.inr ()) ≠ 0 := hi
  have hb' : dropLast b ∈ flatRows T :=
    mem_flatRows (Submodule.mem_sup_right (mem_span_singleton_self _)) ht
  have hbn := dropLast_nonzero hb ht
  have he : K ∙ dropLast b = flatRows T := eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr hb')
    ((flatRows_dim h hc hn).trans (finrank_span_singleton hbn).ge)
  let w := (c (.inr ()))⁻¹ • dropLast c
  have hl : vecMulVec a w ∈ colBlock (K ∙ a) := by
    intro j
    apply mem_span_singleton.mpr
    refine ⟨w j,?_⟩
    funext l
    exact mul_comm _ _
  rw [he]
  exact mem_sup.mpr ⟨_,hl,_,clear_rows le_sup_left hc hn,add_sub_cancel _ _⟩

end IrreducibleTensorCenters
end
end
