module

public import IrreducibleTensorCenters.MatrixFamily

/-! # The column planes of all rank-two differences have no common line -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {K m n : Type} [Field K] [Fintype m] [Fintype n] {S : Set (Matrix m n K)}

/-- Rank-one differences force a common left or a common right support. -/
theorem rank_one_dichotomy (hne : S.Nonempty)
    (hd : ∀ X ∈ S, ∀ Y ∈ S, (X - Y).rank ≤ 1) :
    finrank K (matrixLeft S) ≤ 1 ∨ finrank K (matrixRight S) ≤ 1 := by
  obtain ⟨D,hD⟩ := hne
  by_cases hex : ∃ X ∈ S, X ≠ D
  · obtain ⟨X,hX,hx⟩ := hex
    have hX' : (X - D).rank = 1 :=
      le_antisymm (hd _ hX _ hD) (rank_pos_of_ne_zero (sub_ne_zero.mpr hx))
    have par {A B : Matrix m n K} (ha : A ∈ S) (hb : B ∈ S) (hb' : (B - D).rank = 1) :
        mCols (A - D) ≤ mCols (B - D) ∨
        mCols (A - D).transpose ≤ mCols (B - D).transpose :=
      parallel_of_rank_one hb' (hd _ ha _ hD) (by rw [sub_sub_sub_cancel_right]; exact hd _ ha _ hb)
    by_cases hl : ∀ Y ∈ S, mCols (Y - D) ≤ mCols (X - D)
    · left
      have hm := matrixLeft_le (diffSpan_le_of_shift (D := D) fun Y hy => mem_colBlock.mpr (hl Y hy))
      exact (finrank_mono hm).trans ((finrank_mCols _).trans hX').le
    · push Not at hl
      obtain ⟨Y,hY,hy⟩ := hl
      have hry := (par hY hX hX').resolve_left hy
      have hy' : (Y - D).rank = 1 := by
        apply le_antisymm (hd _ hY _ hD)
        apply rank_pos_of_ne_zero
        intro he
        exact hy (mem_colBlock.mp (by rw [he]; exact zero_mem _))
      right
      have hm : diffSpan K S ≤ rowBlock (mCols (X - D).transpose) := by
        apply diffSpan_le_of_shift (D := D)
        intro Z hz
        rw [mem_rowBlock]
        by_contra hn
        have h1 := (par hz hX hX').resolve_right hn
        have h2 := (par hz hY hy').resolve_right (fun hh => hn (hh.trans hry))
        have h3 : 1 ≤ (Z - D).rank := by
          apply rank_pos_of_ne_zero
          intro he
          exact hn (mem_rowBlock.mp (by rw [he]; exact zero_mem _))
        have he := eq_of_le_of_finrank_le h2 (by rw [finrank_mCols,finrank_mCols,hy']; exact h3)
        exact hy (he.ge.trans h1)
      apply (finrank_mono (matrixRight_le hm)).trans
      rw [finrank_mCols,rank_transpose,hX']
  · left
    have hm : diffSpan K S ≤ colBlock (⊥ : Submodule K (m → K)) := by
      apply diffSpan_le_of_shift (D := D)
      intro X hx
      have he : X = D := by_contra fun h => hex ⟨X,hx,h⟩
      rw [he,sub_self]
      exact zero_mem _
    apply (finrank_mono (matrixLeft_le hm)).trans
    simp

/-- Unlike a rank-two cap on the differences, a rank-one cap passes to the span. -/
theorem rank_one_span (hne : S.Nonempty)
    (hd : ∀ X ∈ S, ∀ Y ∈ S, (X - Y).rank ≤ 1)
    {Z : Matrix m n K} (hz : Z ∈ diffSpan K S) : Z.rank ≤ 1 := by
  rcases rank_one_dichotomy hne hd with hl|hr
  · exact (rank_le_of_colBlock (show Z ∈ colBlock (matrixLeft S) from
      fun j => subset_span ⟨Z,hz,j,rfl⟩)).trans hl
  · exact (rank_le_of_rowBlock (show Z ∈ rowBlock (matrixRight S) from
      fun i => subset_span ⟨Z,hz,i,rfl⟩)).trans hr

variable {a : m → K}

omit [Fintype m] [Fintype n] in
/-- A linear operation on all columns at once. -/
def mapCols (L : (m → K) →ₗ[K] m → K) : Matrix m n K →ₗ[K] Matrix m n K where
  toFun X := Matrix.of fun i j => L (X.col j) i
  map_add' X Y := by
    ext i j
    change L (X.col j + Y.col j) i = _
    rw [map_add]
    rfl
  map_smul' c X := by
    ext i j
    change L (c • X.col j) i = _
    rw [map_smul]
    rfl

omit [Fintype m] [Fintype n] in
theorem mapCols_mCols (L : (m → K) →ₗ[K] m → K) (X : Matrix m n K) :
    mCols (mapCols L X) = (mCols X).map L := by
  change span K (Set.range (L ∘ X.col)) = _
  rw [Set.range_comp,mCols,Submodule.map_span]

theorem mapCols_drop {L : (m → K) →ₗ[K] m → K}
    (ha : a ≠ 0) (hL : L a = 0)
    {X : Matrix m n K} (hx : X.rank ≤ 2)
    (h : X.rank = 2 → a ∈ mCols X) : (mapCols L X).rank ≤ 1 := by
  rw [← finrank_mCols,mapCols_mCols]
  rcases hx.eq_or_lt with he|he
  · let f := L.domRestrict (mCols X)
    have hk : 1 ≤ finrank K f.ker :=
      one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
        ⟨⟨a,h he⟩,show f ⟨a,h he⟩ = 0 from hL,fun h0 => ha (congrArg Subtype.val h0)⟩)
    have hd := f.finrank_range_add_finrank_ker
    rw [finrank_mCols] at hd
    rw [← LinearMap.range_domRestrict]
    change finrank K f.range ≤ 1
    omega
  · apply (Submodule.finrank_map_le _ _).trans
    rw [finrank_mCols]
    omega

theorem exists_rank_two_avoiding (hne : S.Nonempty)
    (hd : ∀ X ∈ S, ∀ Y ∈ S, (X - Y).rank ≤ 2)
    (h : ∃ Z ∈ diffSpan K S, 3 ≤ Z.rank) (ha : a ≠ 0) :
    ∃ X ∈ S, ∃ Y ∈ S, (X - Y).rank = 2 ∧ a ∉ mCols (X - Y) := by
  by_contra! hc
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  let b : m → K := (a i)⁻¹ • a
  let L : (m → K) →ₗ[K] m → K :=
    LinearMap.id - (LinearMap.proj i : (m → K) →ₗ[K] K).smulRight b
  have hL : L a = 0 := by
    change a - a i • ((a i)⁻¹ • a) = 0
    rw [smul_smul,mul_inv_cancel₀ hi,one_smul,sub_self]
  let T := mapCols L '' S
  have hd' : ∀ X ∈ T, ∀ Y ∈ T, (X - Y).rank ≤ 1 := by
    rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩
    rw [← map_sub]
    exact mapCols_drop ha hL (hd _ hX _ hY) (hc _ hX _ hY)
  obtain ⟨Z,hZ,hz⟩ := h
  have hmem : mapCols L Z ∈ diffSpan K T := by
    rw [diffSpan_image]
    exact ⟨Z,hZ,rfl⟩
  have h1 := rank_one_span (hne.image _) hd' hmem
  have hle : mCols Z ≤ mCols (mapCols L Z) ⊔ K ∙ a := by
    rw [mCols_le]
    intro j
    apply mem_sup.mpr
    refine ⟨_,col_mem_mCols (mapCols L Z) j, (Z.col j i) • b, ?_, ?_⟩
    · exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
    · exact sub_add_cancel _ _
  have hh := finrank_mono hle
  have hf := finrank_sup_add_finrank_inf_eq (mCols (mapCols L Z)) (K ∙ a)
  rw [finrank_mCols] at hh
  rw [finrank_mCols,finrank_span_singleton ha] at hf
  omega

end IrreducibleTensorCenters
end
end
