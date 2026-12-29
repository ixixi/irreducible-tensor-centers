module

public import IrreducibleTensorCenters.DimensionSpace
public import IrreducibleTensorCenters.ModelRank

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Matrix
open scoped ENat

theorem dim_predecessor {t : WithBot ℕ∞} {d : ℕ}
    (h : t + 1 ≤ (d : WithBot ℕ∞) + 1) : t ≤ d := by
  cases t with
  | bot => exact bot_le
  | coe t =>
    rw [← WithBot.coe_natCast, ← WithBot.coe_one, ← WithBot.coe_add,
      ← WithBot.coe_add, WithBot.coe_le_coe] at h
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    cases t using ENat.recTopCoe with
    | top => simp at h
    | coe n => exact_mod_cast (Nat.le_of_succ_le_succ (show n+1 ≤ d+1 by exact_mod_cast h))

namespace Singular

abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

variable {K : Type} [Field K]

theorem det_iff (X : Mat K) : X.rank ≤ 2 ↔ X.det = 0 := by
  constructor
  · intro h
    by_contra! he
    rw [rank_of_det_ne_zero he,Fintype.card_fin] at h
    omega
  intro h
  by_contra! bad
  have he : X.rank = Fintype.card (Fin 3) :=
    le_antisymm X.rank_le_card_height (by rw [Fintype.card_fin]; omega)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he))).ne_zero h

theorem det_poly : PolyFn matrixCoords (fun X : Mat K => X.det) := by
  have h : PolyMat matrixCoords (fun X : Mat K => X) := fun i j => .var (i,j)
  exact h.minor id id

theorem dim_upper (K : Type) [Field K] [Infinite K] :
    familyDim matrixCoords (rankCone K 3 3 2) ≤ 8 := by
  let F := fun z : (Fin 3 × Fin 3) → K => Matrix.of fun i j => z (i,j)
  have hp : ∀ i, PolyFn id (fun z => matrixCoords (F z) i) := fun i => .var i
  have hi := (Irred.univ K _).image (F := F) (coord' := matrixCoords) hp
  have hm := (Irred.univ K _).dim_poly_le (coord' := matrixCoords) F hp
  have he : F '' Set.univ = Set.univ := by
    exact Set.eq_univ_of_forall fun X => ⟨matrixCoords X,Set.mem_univ _,rfl⟩
  rw [he] at hi hm
  rw [familyDim_univ,Fintype.card_prod,Fintype.card_fin] at hm
  have ht := hi.dim_drop (Set.subset_univ (rankCone K 3 3 2)) det_poly
    (fun X hX => (det_iff _).mp hX) ⟨1,Set.mem_univ _,by simp⟩
  exact dim_predecessor (d := 8) (by rw [← Nat.cast_succ]; exact ht.trans hm)

theorem not_dense {S : Set (Mat K)}
    (h : ∀ X ∈ S, ∀ Y ∈ S, (X-Y).rank ≤ 2) :
    ∃ f : Mat K → K, PolyFn matrixCoords f ∧ (∀ X ∈ S, f X = 0) ∧
      ∃ Y ∈ rankCone K 3 3 2, f Y ≠ 0 := by
  by_contra! hd
  let D : Mat K := diagonal ![1,1,0]
  let E : Mat K := diagonal ![0,0,1]
  have hd' : D ∈ rankCone K 3 3 2 := (det_iff _).mpr (by simp [D,Fin.prod_univ_succ])
  have he' : E ∈ rankCone K 3 3 2 := (det_iff _).mpr (by simp [E,Fin.prod_univ_succ])
  have hne : (D-E).det ≠ 0 := by simp [D,E,Fin.prod_univ_succ]
  apply hne
  exact hd (fun X => (X-E).det) (det_poly.comp (F := fun X => X-E)
    (fun i => (PolyFn.var i).sub (.const _))) (fun X hX =>
      hd (fun Y => (X-Y).det) (det_poly.comp (F := fun Y => X-Y)
        (fun i => (PolyFn.const _).sub (.var i))) (fun Y hY =>
          (det_iff _).mp (h X hX Y hY)) E he') D hd'

theorem dim_family [Infinite K] {S : Set (Mat K)} (hs : S ⊆ rankCone K 3 3 2)
    (h : ∀ X ∈ S, ∀ Y ∈ S, (X-Y).rank ≤ 2) :
    familyDim matrixCoords S ≤ 7 := by
  obtain ⟨f,hf,h0,hne⟩ := not_dense h
  have drop := (rankCone_irred K 3 3 2).dim_drop hs hf h0 hne
  exact dim_predecessor (d := 7) (by rw [← Nat.cast_succ]; exact drop.trans (dim_upper K))

end Singular
end IrreducibleTensorCenters
