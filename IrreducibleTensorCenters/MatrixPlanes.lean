module

public import IrreducibleTensorCenters.MatrixTools
public import IrreducibleTensorCenters.MatrixClosed

/-! # An incidence lemma for the planes of a rank-two family -/

@[expose] public section
namespace IrreducibleTensorCenters

open Matrix Module Submodule

variable {K : Type} [Field K]

section Planes

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A plane outside a three-space meets it in at most a line. -/
theorem outside_inf_le_one {U T : Submodule K V} (hu : finrank K U = 2)
    (h : ¬ U ≤ T) : finrank K ↥(U ⊓ T) ≤ 1 := by
  by_contra! hh
  have he : U ⊓ T = U := eq_of_le_of_finrank_le inf_le_left (by omega)
  exact h (he.ge.trans inf_le_right)

theorem meet_plane_pos {U V' : Submodule K V} (hu : finrank K U = 2)
    (hv : finrank K V' = 2) (h : finrank K ↥(U ⊔ V') ≤ 3) :
    1 ≤ finrank K ↥(U ⊓ V') := by
  have := finrank_sup_add_finrank_inf_eq U V'
  omega

/-- Projective lines meeting pairwise are concurrent if they span more than a plane. -/
theorem planes_common_vector {ι : Type} (P : ι → Submodule K V)
    (dim : ∀ i, finrank K (P i) = 2)
    (pair : ∀ i j, finrank K ↥(P i ⊔ P j) ≤ 3)
    (big : ∀ T : Submodule K V, (∀ i, P i ≤ T) → 4 ≤ finrank K T) :
    ∃ a : V, a ≠ 0 ∧ ∀ i, a ∈ P i := by
  have outside (T : Submodule K V) (ht : finrank K T ≤ 3) : ∃ i, ¬ P i ≤ T := by
    by_contra! h
    have := big T h
    omega
  obtain ⟨i,_⟩ := outside ⊥ (by simp)
  obtain ⟨j,hj⟩ := outside (P i) (by rw [dim]; decide)
  let T := P j ⊔ P i
  let L := P j ⊓ P i
  have hd (x y : ι) := meet_plane_pos (dim x) (dim y) (pair x y)
  have hout (k : ι) (hk : ¬ P k ≤ T) : P k ⊓ T = L := by
    have hl := outside_inf_le_one (dim k) hk
    have eqm (x : ι) (hx : P x ≤ T) : P k ⊓ P x = P k ⊓ T :=
      eq_of_le_of_finrank_le (inf_le_inf_left _ hx) (hl.trans (hd k x))
    have hi := (eqm i le_sup_right).ge.trans inf_le_right
    have hj' := (eqm j le_sup_left).ge.trans inf_le_right
    exact eq_of_le_of_finrank_le (le_inf hj' hi)
      ((outside_inf_le_one (dim j) hj).trans ((hd k i).trans (finrank_mono (eqm i le_sup_right).le)))
  obtain ⟨k,hk⟩ := outside T (pair j i)
  obtain ⟨a,ha,han⟩ := exists_mem_ne_zero_of_ne_bot (one_le_finrank_iff.mp (hd j i))
  refine ⟨a,han,?_⟩
  intro x
  by_cases hx : P x ≤ T
  · have eq : P k ⊓ P x = P k ⊓ T :=
      eq_of_le_of_finrank_le (inf_le_inf_left _ hx)
        ((outside_inf_le_one (dim k) hk).trans (hd k x))
    exact (((eq.trans (hout k hk)).ge).trans inf_le_right) ha
  · exact ((hout x hx).ge.trans inf_le_left) ha

end Planes

section Families

variable {m n p A σ : Type}
variable {coord : A → σ → K} {S : Set A} {P : A → Matrix m n K}

theorem PolyMat.fromCols_const (hp : PolyMat coord P) (D : Matrix m p K) :
    PolyMat coord (fun x => D.fromCols (P x)) := by
  rintro i (j|j)
  · exact .const _
  · exact hp i j

theorem PolyMat.fromRows_const (hp : PolyMat coord P) (D : Matrix p n K) :
    PolyMat coord (fun x => D.fromRows (P x)) := by
  rintro (i|i) j
  · exact .const _
  · exact hp i j

variable [Fintype m] [Fintype n]

/-- Left support has dimension at least k. -/
def ColDimGe (P : A → Matrix m n K) (S : Set A) (k : ℕ) : Prop :=
  ∀ T : Submodule K (m → K), (∀ x ∈ S, mCols (P x) ≤ T) → k ≤ finrank K T

theorem realize_mCols (T : Submodule K (m → K)) :
    ∃ D : Matrix m (Fin (finrank K T)) K, mCols D = T := by
  let b := Module.finBasis K T
  refine ⟨Matrix.of fun i j => (b j).val i, ?_⟩
  change Submodule.span K (Set.range (T.subtype ∘ b)) = T
  rw [Set.range_comp, ← Submodule.map_span,b.span_eq,T.map_subtype_top]

/-- A fixed inclusion of column spaces is a rank test after adjoining columns. -/
theorem rank_fromCols_le_iff {p : Type} [Fintype p] (D : Matrix m p K) (X : Matrix m n K) :
    (D.fromCols X).rank ≤ D.rank ↔ mCols X ≤ mCols D := by
  rw [← finrank_mCols, mCols_fromCols, ← finrank_mCols]
  constructor
  · intro h
    have he := eq_of_le_of_finrank_le le_sup_left h
    exact le_sup_right.trans he.ge
  · intro h
    rw [sup_eq_left.mpr h]

/-- Passing to the rank-two part preserves the total support. -/
theorem ColDimGe.rank_two (hi : Irred coord S) (hp : PolyMat coord P)
    {k : ℕ} (h : ColDimGe P S k) (hb : ∀ x ∈ S, (P x).rank ≤ 2)
    (he : ∃ x ∈ S, (P x).rank = 2) :
    ColDimGe P {x ∈ S | (P x).rank = 2} k := by
  intro T hT
  obtain ⟨D,hD⟩ := realize_mCols T
  rw [← hD] at hT ⊢
  apply h
  have hal : ∀ x ∈ S, (P x).rank ≤ 1 ∨ (D.fromCols (P x)).rank ≤ D.rank := by
    intro x hx
    by_cases h1 : (P x).rank ≤ 1
    · exact .inl h1
    · exact .inr ((rank_fromCols_le_iff _ _).mpr (hT x ⟨hx,by have := hb x hx; omega⟩))
  rcases hi.rank_or hp (hp.fromCols_const D) hal with h1|h2
  · obtain ⟨x,hx,hx'⟩ := he
    have := h1 x hx
    omega
  · exact fun x hx => (rank_fromCols_le_iff _ _).mp (h2 x hx)

/-- A disjoint pair of column planes would force all rows into a fixed plane. -/
theorem pair_intersect (hi : Irred coord S) (hp : PolyMat coord P)
    (hb : ∀ x ∈ S, (P x).rank ≤ 2)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (P x - P y).rank ≤ 2)
    (hr : ColDimGe (fun x => (P x).transpose) S 3)
    {x : A} (hx : x ∈ S) (hx' : (P x).rank = 2) :
    ∀ y ∈ S, finrank K ↥(mCols (P x) ⊔ mCols (P y)) ≤ 3 := by
  have hboth : ∀ y ∈ S, ((P x).fromCols (P y)).rank ≤ 3 ∨
      ((P x).fromRows (P y)).rank ≤ 2 := by
    intro y hy
    by_cases hu : Disjoint (mCols (P x)) (mCols (P y))
    · exact .inr ((rank_fromRows_le_sub_of_disjoint _ _ hu).trans (hd x hx y hy))
    · have hh : 1 ≤ finrank K ↥(mCols (P x) ⊓ mCols (P y)) :=
        one_le_finrank_iff.mpr fun e => hu (disjoint_iff.mpr e)
      have hf := finrank_sup_add_finrank_inf_eq (mCols (P x)) (mCols (P y))
      rw [finrank_mCols,finrank_mCols] at hf
      have := hb y hy
      left
      rw [rank_fromCols]
      omega
  rcases hi.rank_or (hp.fromCols_const (P x)) (hp.fromRows_const (P x)) hboth with hl|hr'
  · intro y hy
    rw [← rank_fromCols]
    exact hl y hy
  · have ht : finrank K (mCols (P x).transpose) = 2 := by
      rw [finrank_mCols,rank_transpose,hx']
    have h3 := hr (mCols (P x).transpose) (by
      intro y hy
      have hs := hr' y hy
      rw [rank_fromRows] at hs
      have he := eq_of_le_of_finrank_le le_sup_left (hs.trans ht.ge)
      exact le_sup_right.trans he.ge)
    omega

/-- A nonconstant rank-two part and sufficient total supports force one
common nonzero column direction on the rank-two part. -/
theorem col_common_vector (hi : Irred coord S) (hp : PolyMat coord P)
    (hb : ∀ x ∈ S, (P x).rank ≤ 2) (he : ∃ x ∈ S, (P x).rank = 2)
    (hd : ∀ x ∈ S, ∀ y ∈ S, (P x - P y).rank ≤ 2)
    (hl : ColDimGe P S 4) (hr : ColDimGe (fun x => (P x).transpose) S 3) :
    ∃ a : m → K, a ≠ 0 ∧ ∀ x ∈ S, (P x).rank = 2 → a ∈ mCols (P x) := by
  let I := {x : A // x ∈ S ∧ (P x).rank = 2}
  let Q : I → Submodule K (m → K) := fun x => mCols (P x.val)
  have hdim (x : I) : finrank K (Q x) = 2 := (finrank_mCols _).trans x.property.2
  have hint (x y : I) : finrank K ↥(Q x ⊔ Q y) ≤ 3 :=
    pair_intersect hi hp hb hd hr x.property.1 x.property.2 _ y.property.1
  have hbig (T) (h : ∀ i, Q i ≤ T) : 4 ≤ finrank K T :=
    ColDimGe.rank_two hi hp hl hb he T (fun x hx => h ⟨x,hx⟩)
  obtain ⟨a,ha,h⟩ := planes_common_vector Q hdim hint hbig
  exact ⟨a,ha,fun x hx hx' => h ⟨x,hx,hx'⟩⟩

end Families

end IrreducibleTensorCenters
end
