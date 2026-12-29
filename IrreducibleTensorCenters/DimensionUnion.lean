module

public import IrreducibleTensorCenters.DimensionCriteria

/-! # Dimension comparisons without an irreducibility assumption -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Module MvPolynomial
open scoped ENat
variable {A B σ τ K : Type} [Field K] {coord : A → σ → K} {coord' : B → τ → K} {S T : Set A}

theorem krull_union_upper {α : Type} [Preorder α] {X Y Z : Set α}
    (hx : ∀ a ∈ X, ∀ b, a ≤ b → b ∈ X)
    (hy : ∀ a ∈ Y, ∀ b, a ≤ b → b ∈ Y) (hz : Z ⊆ X ∪ Y) :
    Order.krullDim Z ≤ max (Order.krullDim X) (Order.krullDim Y) := by
  apply sSup_le
  rintro _ ⟨l,rfl⟩
  have h (U : Set α) (up : ∀ a ∈ U, ∀ b, a ≤ b → b ∈ U) (hu : l.head.val ∈ U) :
      (l.length : WithBot ℕ∞) ≤ Order.krullDim U := by
    let c : LTSeries U := ⟨l.length,fun i => ⟨(l i).val,up _ hu _ (l.head_le i)⟩,
      fun i => l.step i⟩
    exact Order.LTSeries.length_le_krullDim c
  exact (hz l.head.property).elim
    (fun hu => (h X hx hu).trans (le_max_left ..))
    (fun hu => (h Y hy hu).trans (le_max_right ..))

theorem familyDim_union (coord : A → σ → K) (S T : Set A) :
    familyDim coord (S ∪ T) = max (familyDim coord S) (familyDim coord T) := by
  refine le_antisymm ?_ (max_le (familyDim_mono _ Set.subset_union_left)
    (familyDim_mono _ Set.subset_union_right))
  have eq : pointIdeal coord (S ∪ T) = pointIdeal coord S ⊓ pointIdeal coord T := by
    ext p
    simp only [mem_pointIdeal,Submodule.mem_inf]
    exact ⟨fun a => ⟨fun x hx => a x (.inl hx),fun x hx => a x (.inr hx)⟩,
      fun a x hx => hx.elim (a.1 x) (a.2 x)⟩
  simp only [familyDim,ringKrullDim_quotient]
  refine krull_union_upper (fun x h y e => ?_) (fun x h y e => ?_) ?_
  · exact le_trans (show pointIdeal coord S ≤ x.asIdeal from h)
      (show x.asIdeal ≤ y.asIdeal from e)
  · exact le_trans (show pointIdeal coord T ≤ x.asIdeal from h)
      (show x.asIdeal ≤ y.asIdeal from e)
  exact fun p hp => p.isPrime.inf_le.mp (eq.ge.trans hp)

/-- Noetherian induction directly on the ideals of sets of rational points. -/
theorem point_induction [Finite σ] (coord : A → σ → K) (P : Set A → Prop)
    (irr : ∀ U, Irred coord U → P U)
    (join : ∀ U V, P U → P V → P (U ∪ V)) (hn : S.Nonempty) : P S := by
  classical
  suffices ∀ I : Ideal (MvPolynomial σ K), ∀ U : Set A,
      U.Nonempty → pointIdeal coord U = I → P U from this _ _ hn rfl
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    rintro U hne rfl
    by_cases hi : Irred coord U
    · exact irr U hi
    have a : ¬ (∀ {f g : A → K}, PolyFn coord f → PolyFn coord g →
        (∃ x ∈ U, f x ≠ 0) → (∃ x ∈ U, g x ≠ 0) → ∃ x ∈ U, f x ≠ 0 ∧ g x ≠ 0) :=
      fun h => hi ⟨hne,h⟩
    push Not at a
    obtain ⟨f,g,hf,hg,⟨x,hx,hfx⟩,⟨y,hy,hgy⟩,bad⟩ := a
    have sub (q : A → K) (hq : PolyFn coord q) (z : A) (hz : z ∈ U) (ne : q z ≠ 0)
        (hne : {w ∈ U | q w = 0}.Nonempty) : P {w ∈ U | q w = 0} := by
      apply ih _ _ _ hne rfl
      refine lt_of_le_not_ge (pointIdeal_anti coord (fun _ h => h.1)) ?_
      obtain ⟨p,hp⟩ := hq.to_mv
      intro e
      exact ne ((hp z).symm.trans ((mem_pointIdeal p).mp
        (e ((mem_pointIdeal p).mpr fun w hw => (hp w).trans hw.2)) z hz))
    have split : U = {w ∈ U | f w = 0} ∪ {w ∈ U | g w = 0} := by
      ext w
      exact ⟨fun hw => (eq_or_ne (f w) 0).elim (fun h => .inl ⟨hw,h⟩)
        (fun h => .inr ⟨hw,bad w hw h⟩),fun h => h.elim And.left And.left⟩
    rw [split]
    exact join _ _ (sub f hf x hx hfx ⟨y,hy,Classical.byContradiction fun h => hgy (bad y hy h)⟩)
      (sub g hg y hy hgy ⟨x,hx,bad x hx hfx⟩)

theorem dim_rational_image [Finite σ] [Finite τ] (hne : S.Nonempty) (F : A → B)
    (h : ∀ i, ∃ f g, PolyFn coord f ∧ PolyFn coord g ∧
      ∀ x ∈ S, g x ≠ 0 ∧ coord' (F x) i * g x = f x) :
    familyDim coord' (F '' S) ≤ familyDim coord S := by
  revert h
  refine point_induction coord (fun S => (∀ i, ∃ f g, PolyFn coord f ∧ PolyFn coord g ∧
    ∀ x ∈ S, g x ≠ 0 ∧ coord' (F x) i * g x = f x) → familyDim coord' (F '' S) ≤ familyDim coord S)
    (fun _ hi => hi.dim_image_le F) ?_ hne
  · intro S T ih jh h
    have r {U : Set A} (hu : U ⊆ S ∪ T) :
        ∀ i, ∃ f g, PolyFn coord f ∧ PolyFn coord g ∧
        ∀ x ∈ U, g x ≠ 0 ∧ coord' (F x) i * g x = f x := by
      intro i
      obtain ⟨f,g,hf,hg,p⟩ := h i
      exact ⟨f,g,hf,hg,fun x hx => p x (hu hx)⟩
    rw [Set.image_union,familyDim_union,familyDim_union]
    exact max_le_max (ih (r Set.subset_union_left)) (jh (r Set.subset_union_right))

theorem dim_affine_injective [Fintype σ] [Fintype τ] {X : Set (σ → K)}
    (hne : X.Nonempty) (f : (σ → K) →ₗ[K] (τ → K)) (c : τ → K)
    (h : ∀ x ∈ diffSpan K X, f x = 0 → x = 0) :
    familyDim id ((fun x => f x + c) '' X) = familyDim id X := by
  revert h
  refine point_induction id (fun X => (∀ x ∈ diffSpan K X, f x = 0 → x = 0) →
    familyDim id ((fun x => f x + c) '' X) = familyDim id X)
    (fun _ hi => hi.dim_affine_image f c) ?_ hne
  · intro S T ih jh h
    have r {U : Set (σ → K)} (hu : U ⊆ S ∪ T) : ∀ x ∈ diffSpan K U, f x = 0 → x = 0 := by
      have e : diffSpan K U ≤ diffSpan K (S ∪ T) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨x,hx,y,hy,rfl⟩
        exact sub_mem_diffSpan K (hu hx) (hu hy)
      exact fun x hx => h x (e hx)
    rw [Set.image_union,familyDim_union,familyDim_union,ih (r Set.subset_union_left),
      jh (r Set.subset_union_right)]

end IrreducibleTensorCenters
