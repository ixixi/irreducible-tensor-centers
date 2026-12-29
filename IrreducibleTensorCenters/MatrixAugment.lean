module

public import IrreducibleTensorCenters.MatrixPlanes

/-! # The common-column construction, used twice -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {K m n A σ : Type} [Field K]
variable {coord : A → σ → K} {S : Set A} {P : A → Matrix m n K}

/-- Append one fixed column. -/
def augment (a : m → K) (X : Matrix m n K) : Matrix m (n ⊕ Unit) K :=
  X.fromCols (replicateCol Unit a)

theorem PolyMat.augment (hp : PolyMat coord P) (a : m → K) :
    PolyMat coord (fun x => IrreducibleTensorCenters.augment a (P x)) := by
  rintro i (j|j)
  · exact hp i j
  · exact .const _

theorem mCols_augment (a : m → K) (X : Matrix m n K) :
    mCols (augment a X) = mCols X ⊔ K ∙ a := by
  unfold augment
  rw [mCols_fromCols]
  congr 1
  apply le_antisymm
  · exact mCols_le.mpr fun _ => mem_span_singleton_self _
  · exact (span_singleton_le_iff_mem _ _).mpr (col_mem_mCols (replicateCol Unit a) ())

variable [Fintype m] [Fintype n]

omit [Fintype m] in
theorem rank_augment_sub (a : m → K) (X Y : Matrix m n K) :
    (augment a X - augment a Y).rank = (X - Y).rank := by
  have he : augment a X - augment a Y = augment 0 (X - Y) := by
    ext i j
    cases j <;> simp [augment]
  rw [he, ← finrank_mCols, mCols_augment,span_singleton_eq_bot.mpr rfl, sup_bot_eq, finrank_mCols]

/-- The common line belongs to every rank-two column space, and adjoining it to
the lower-rank members also leaves the rank at most two. -/
theorem augment_rank_two (hi : Irred coord S) (hp : PolyMat coord P)
    (hb : ∀ x ∈ S, (P x).rank ≤ 2) (he : ∃ x ∈ S, (P x).rank = 2)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (P x - P y).rank ≤ 2)
    (hl : ColDimGe P S 4) (hr : ColDimGe (fun x => (P x).transpose) S 3) :
    ∃ a : m → K, a ≠ 0 ∧ ∀ x ∈ S, (augment a (P x)).rank ≤ 2 := by
  obtain ⟨a,ha,h⟩ := col_common_vector hi hp hb he hd hl hr
  refine ⟨a,ha,?_⟩
  intro x hx
  rw [← finrank_mCols,mCols_augment]
  have h2 := hb x hx
  rcases h2.eq_or_lt with h2'|h2'
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr (h _ hx h2')),finrank_mCols]
    exact h2
  · have hf := finrank_sup_add_finrank_inf_eq (mCols (P x)) (K ∙ a)
    rw [finrank_mCols,finrank_span_singleton ha] at hf
    omega

omit [Fintype m] in
/-- With a zero member the augmented rows gain one dimension. -/
theorem augment_rows_big {a : m → K} (ha : a ≠ 0) (hz : ∃ x ∈ S, P x = 0)
    (hr : ColDimGe (fun x => (P x).transpose) S 3) :
    ColDimGe (fun x => (augment a (P x)).transpose) S 4 := by
  intro T ht
  let f : T →ₗ[K] n → K := (LinearMap.funLeft K K (Sum.inl : n → n ⊕ Unit)).comp T.subtype
  have hdim : 3 ≤ finrank K f.range := by
    apply hr
    intro x hx
    rw [mCols_le]
    intro i
    exact ⟨⟨(augment a (P x)).row i,ht x hx (col_mem_mCols _ i)⟩, rfl⟩
  obtain ⟨x,hx,h0⟩ := hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  let v : T := ⟨(augment a (P x)).row i,ht x hx (col_mem_mCols _ i)⟩
  have hv : v ∈ f.ker := by
    rw [LinearMap.mem_ker]
    ext j
    change P x i j = 0
    rw [h0]
    rfl
  have hn : v ≠ 0 := fun h => hi (congrFun (congrArg Subtype.val h) (Sum.inr ()))
  have hk := one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨v,hv,hn⟩)
  have := f.finrank_range_add_finrank_ker
  omega

/-- A column and a row that border the entire family without raising
its rank past two. The corner entry decides the two branches below. -/
theorem border_rank_two (hi : Irred coord S) (hp : PolyMat coord P)
    (hz : ∃ x ∈ S, P x = 0)
    (hb : ∀ x ∈ S, (P x).rank ≤ 2) (he : ∃ x ∈ S, (P x).rank = 2)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (P x - P y).rank ≤ 2)
    (hl : ColDimGe P S 4) (hr : ColDimGe (fun x => (P x).transpose) S 3) :
    ∃ a : m → K, a ≠ 0 ∧ ∃ b : n ⊕ Unit → K, b ≠ 0 ∧
      ∀ x ∈ S, (augment b (augment a (P x)).transpose).rank ≤ 2 := by
  obtain ⟨a,ha,ha'⟩ := augment_rank_two hi hp hb he hd hl hr
  let Q (x : A) := (augment a (P x)).transpose
  have hq : PolyMat coord Q := (hp.augment a).transpose
  have hb' (x) (hx : x ∈ S) : (Q x).rank ≤ 2 := by
    unfold Q
    rw [rank_transpose]
    exact ha' _ hx
  have he' : ∃ x ∈ S, (Q x).rank = 2 := by
    obtain ⟨x,hx,hx'⟩ := he
    have hm : mCols (P x) ≤ mCols (augment a (P x)) := by rw [mCols_augment]; exact le_sup_left
    refine ⟨x,hx,le_antisymm (hb' _ hx) ?_⟩
    unfold Q
    rw [rank_transpose,← hx',← finrank_mCols,← finrank_mCols]
    exact finrank_mono hm
  have hd' (x) (hx : x ∈ S) (y) (hy : y ∈ S) : (Q x - Q y).rank ≤ 2 := by
    unfold Q
    rw [← transpose_sub,rank_transpose,rank_augment_sub]
    exact hd _ hx _ hy
  have hr' : ColDimGe (fun x => (Q x).transpose) S 3 := by
    intro T ht
    apply le_trans (show 3 ≤ 4 by decide)
    apply hl
    intro x hx
    have ht' := ht x hx
    change mCols (augment a (P x)) ≤ T at ht'
    rw [mCols_augment] at ht'
    exact le_sup_left.trans ht'
  exact ⟨a,ha,augment_rank_two hi hq hb' he' hd' (augment_rows_big ha hz hr) hr'⟩

end IrreducibleTensorCenters
end
end
