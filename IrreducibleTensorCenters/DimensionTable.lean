module

public import IrreducibleTensorCenters.ModelExceptional
public import IrreducibleTensorCenters.ExtremalBinary
public import IrreducibleTensorCenters.DimensionCriteria
public import IrreducibleTensorCenters.LowExamples

/-! # Both dimensions on the same families -/
@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset
open scoped ENat
variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι] [Field K]

namespace ProductCone
variable [∀ i, NeZero (n i)] (i j k : ι) (v : Fin (n j)) (w : Fin (n k))

def putLinear : Matrix (Fin (n i)) (Fin 4) K →ₗ[K] Arr n K where
  toFun := putMatrix i j k v w
  map_add' X Y := by
    funext x
    simp only [putMatrix,Pi.add_apply,Matrix.add_apply]
    split <;> simp
  map_smul' c X := by
    funext x
    simp only [putMatrix,Pi.smul_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

omit [DecidableEq ι] [Fintype ι] in
theorem upper : finrank K (diffSpan K (family i j k v w K)) ≤ 4 * n i := by
  rw [family_as_image]
  let L := putLinear (K := K) i j k v w
  change finrank K (diffSpan K (L '' rankCone K (n i) 4 1)) ≤ _
  rw [diffSpan_image]
  exact (finrank_mono (LinearMap.map_le_range ..)).trans
    (L.finrank_range_le.trans (by simp [finrank_matrix,Nat.mul_comm]))

theorem span_dim (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hv : v ≠ 0) (hw : w ≠ 0) :
    finrank K (diffSpan K (family i j k v w K)) = 4 * n i :=
  le_antisymm (upper i j k v w) (lower i j k v w ij ik jk hv hw)

theorem dimensions (K : Type) [Field K] [Infinite K]
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hv : v ≠ 0) (hw : w ≠ 0) :
    familyDim id (family i j k v w K) = ((n i + 3 : ℕ) : WithBot ℕ∞) ∧
    finrank K (diffSpan K (family i j k v w K)) = 4 * n i :=
  ⟨familyDim_eq i j k v w K ij ik jk hv hw,span_dim i j k v w ij ik jk hv hw⟩

end ProductCone

theorem binary_proper_span (K : Type) [Field K] [Infinite K] :
    ∃ S : Set (Arr (fun _ : Fin 3 => 2) K), Candidate S ∧ diffSpan K S = ⊤ ∧
      zClosure S ≠ Set.univ ∧ familyDim id S = 5 := by
  let n : Fin 3 → ℕ := fun _ => 2
  let S : Set (Arr n K) := ProductCone.family 0 1 2 (1 : Fin 2) (1 : Fin 2) K
  have hc : Candidate S :=
    ⟨ProductCone.irred ..,ProductCone.cond _ _ _ _ _,ProductCone.no_center _ _ _ _ _
      (by decide) (by decide) (by decide)⟩
  have h : familyDim id S = 5 ∧ finrank K (diffSpan K S) = 8 := by
    simpa [S,n] using (ProductCone.dimensions (n:=n) 0 1 2 1 1 K
      (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨S,hc,(binary_full (by simp) (fun _ => rfl)).mp h.2,?_,h.1⟩
  intro hu
  have e := h.1
  rw [← familyDim_closure,hu,familyDim_univ,Fintype.card_pi] at e
  simp [n] at e

theorem dim_sampleCut_eq {S : Set (Arr n K)} {I : Finset ι}
    (hi : Irred id S) (D : Arr n K) {m p : ℕ}
    {a : Fin m → Word n} {b : Fin p → Word n}
    (ha : Samples (cutSupport S I) a) (hb : Samples (cutSupport S Iᶜ) b) :
    familyDim matrixCoords (sampleCut I a b '' ((fun x => x-D) '' S)) = familyDim id S :=
  le_antisymm (((hi.translate D).dim_poly_le (sampleCut I a b)
    (fun i => .var (splice I (a i.1) (b i.2)))).trans_eq (hi.dim_sub D))
    (dim_sampleCut hi D ha hb)

theorem rankCone_closed (K : Type) [Field K] (m p k : ℕ) :
    zClosure (matrixCoords '' rankCone K m p k) = matrixCoords '' rankCone K m p k := by
  refine Set.Subset.antisymm ?_ (subset_zClosure _)
  intro x hx
  let M (y : Fin m × Fin p → K) := Matrix.of (fun i j => y (i,j))
  refine ⟨M x,?_,rfl⟩
  exact rank_on_closure (M:=M) (fun i j => .var (i,j))
    (by rintro _ ⟨a,ha,rfl⟩; exact ha) x hx

theorem linear_dimensions [Infinite K] {σ : Type} [Fintype σ] (W : Submodule K (σ → K)) :
    familyDim id (↑W : Set (σ → K)) = (finrank K W : WithBot ℕ∞) ∧
      finrank K (diffSpan K (↑W : Set (σ → K))) = finrank K W :=
  ⟨familyDim_submodule W,by rw [diffSpan_submodule]⟩

theorem tangent_dimensions [Infinite K] {W : Submodule K (Arr n K)} (h : IsTangent W) :
    familyDim id (↑W : Set (Arr n K)) = ((1 + ∑ i, (n i - 1) : ℕ) : WithBot ℕ∞) ∧
      finrank K (diffSpan K (↑W : Set (Arr n K))) = 1 + ∑ i, (n i - 1) := by
  rw [← h.finrank_eq]
  exact linear_dimensions W

theorem LowBlock.dimensions [Infinite K] (B : LowBlock.BoxSet n) :
    familyDim id (↑(LowBlock.full K B) : Set (Arr n K)) =
      ((∏ i, (B i).card : ℕ) : WithBot ℕ∞) ∧
      finrank K (diffSpan K (↑(LowBlock.full K B) : Set (Arr n K))) = ∏ i, (B i).card := by
  rw [← LowBlock.dim K B]
  exact linear_dimensions _

theorem LowBlock.pair_dimensions (K : Type) [Field K] [Infinite K] (B : LowBlock.BoxSet n)
    {i j : ι} (ne : i ≠ j) (hi : (B i).card = univ.sup n) (hj : (B j).card = 2)
    (ht : ∀ r, r ≠ i → r ≠ j → (B r).card = 1) :
    familyDim id (↑(LowBlock.full K B) : Set (Arr n K)) =
      ((2 * univ.sup n : ℕ) : WithBot ℕ∞) ∧
      finrank K (diffSpan K (↑(LowBlock.full K B) : Set (Arr n K))) = 2 * univ.sup n := by
  classical
  have tail : ∏ r ∈ ({i,j} : Finset ι)ᶜ, (B r).card = 1 := by
    refine prod_eq_one fun r hr => ?_
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hr
    exact ht r hr.1 hr.2
  have a := dimensions (K:=K) B
  rwa [← prod_mul_prod_compl {i,j},tail,mul_one,prod_insert (by simp [ne]),prod_singleton,
    hi,hj,Nat.mul_comm _ 2] at a

theorem LowBlock.triple_dimensions (K : Type) [Field K] [Infinite K] (B : LowBlock.BoxSet n)
    {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : (B i).card = 2) (hj : (B j).card = 2) (hk : (B k).card = 2)
    (ht : ∀ r, r ≠ i → r ≠ j → r ≠ k → (B r).card = 1) :
    familyDim id (↑(LowBlock.full K B) : Set (Arr n K)) = 8 ∧
      finrank K (diffSpan K (↑(LowBlock.full K B) : Set (Arr n K))) = 8 := by
  have tail : ∏ r ∈ ({i,j,k} : Finset ι)ᶜ, (B r).card = 1 := by
    refine prod_eq_one fun r hr => ?_
    simp only [mem_compl,mem_insert,mem_singleton,not_or] at hr
    exact ht r hr.1 hr.2.1 hr.2.2
  have a := dimensions (K:=K) B
  rw [← prod_mul_prod_compl {i,j,k},tail,mul_one,prod_insert (by simp [ij,ik]),
    prod_insert (by simp [jk]),prod_singleton,hi,hj,hk] at a
  norm_num at a
  exact a

theorem FourChart.dimensions (K : Type) [Field K] [Infinite K] :
    familyDim id (FourChart.model K) = 3 ∧
      finrank K (diffSpan K (FourChart.model K)) = 9 :=
  ⟨FourChart.familyDim_eq K,FourChart.model_dim K⟩

end IrreducibleTensorCenters
