module

public import IrreducibleTensorCenters.RigidSim
public import IrreducibleTensorCenters.MatrixFour
import Mathlib.Tactic.LinearCombination

/-! # The normalized model and its translated symmetric direction space -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Two

namespace Two

variable {K : Type} [Field K]

/-- For binary indices, the sum encodes the unordered pair. -/
def ord (i j : Fin 2) : Fin 3 := ⟨i.val + j.val,by omega⟩

/-- In the crossed flattening, each row and each column belongs to
the space of symmetric two-by-two matrices, in every characteristic. -/
def symPull : Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix Ix Ix K where
  toFun X := Matrix.of fun a b => X (ord a.1 b.1) (ord a.2 b.2)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem symPull_symm (X : Matrix (Fin 3) (Fin 3) K) (a b : Ix) :
    symPull X a b = symPull X b a := by
  have h (i j : Fin 2) : ord i j = ord j i := Fin.ext (Nat.add_comm _ _)
  simp only [symPull,LinearMap.coe_mk,AddHom.coe_mk,of_apply]
  rw [h a.1,h a.2]

def symProd (P : M K) : Matrix (Fin 3) (Fin 3) K :=
  P.det⁻¹ • !![P 0 0 * P 0 0, P 0 0 * P 0 1, P 0 1 * P 0 1;
    P 0 0 * P 1 0, P 0 1 * P 1 0, P 0 1 * P 1 1;
    P 1 0 * P 1 0, P 1 0 * P 1 1, P 1 1 * P 1 1]

def offset (K : Type) [Field K] : Matrix Ix Ix K :=
  Matrix.of fun a b => if (a = (0,0) ∧ b = (1,1)) ∨ (a = (1,1) ∧ b = (0,0)) then 1 else 0

theorem square_symProd (P : M K) (hp : P.det ≠ 0) :
    square P = symPull (symProd P) + offset K := by
  have h : P.det⁻¹ * (P 0 0 * P 1 1) = P.det⁻¹ * (P 0 1 * P 1 0) + 1 := by
    rw [add_comm,← sub_eq_iff_eq_add,← mul_sub,← det_fin_two,inv_mul_cancel₀ hp]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [square,symPull,symProd,ord,offset,hp] <;> first | exact h | linear_combination h | ring

theorem squares_direction_le (K : Type) [Field K] :
    diffSpan K (squares K) ≤ LinearMap.range symPull := by
  apply span_le.mpr
  rintro _ ⟨_,⟨P,hp,rfl⟩,_,⟨Q,hq,rfl⟩,rfl⟩
  exact ⟨symProd P - symProd Q,by
    rw [map_sub,square_symProd P hp,square_symProd Q hq,add_sub_add_right_eq_sub]⟩

theorem squares_direction (K : Type) [Field K] [Infinite K] :
    diffSpan K (squares K) = LinearMap.range symPull := by
  apply eq_of_le_of_finrank_le (squares_direction_le K)
  exact ((symPull (K := K)).finrank_range_le).trans ((show finrank K (Matrix (Fin 3) (Fin 3) K) = 9 by
    simp [finrank_matrix]).le.trans (square_lower K))

theorem squares_dim (K : Type) [Field K] [Infinite K] :
    finrank K (diffSpan K (squares K)) = 9 := by
  apply le_antisymm _ (square_lower K)
  rw [squares_direction]
  exact ((symPull (K := K)).finrank_range_le).trans (by simp [finrank_matrix])

/-- A symmetric rank-one matrix in the normalized affine space is in the
model itself. The proof uses a nonzero row without extracting square roots. -/
theorem square_of_equations (Y : Matrix Ix Ix K)
    (h : ∀ a b c d, Y a b * Y c d = Y a d * Y c b)
    (hs : ∀ a b, Y a b = Y b a)
    (hu : Y (0,0) (1,1) - Y (0,1) (1,0) = 1) :
    Y ∈ squares K := by
  obtain ⟨a,ha⟩ : ∃ a, Y a a ≠ 0 := by
    by_contra! hz
    have zz (a b : Ix) : Y a b = 0 := by
      have t := h a b b a
      rw [hz,zero_mul,← hs a b] at t
      exact (mul_eq_zero.mp t).elim id id
    simp [zz] at hu
  let P : M K := Matrix.of (fun i j => Y a (i,j))
  have e (b c : Ix) : Y a b * Y a c = Y a a * Y b c := by
    rw [hs a b,h b a a c,mul_comm]
  have hp : P.det = Y a a := by
    simp only [P,det_fin_two,of_apply]
    rw [e,e,← mul_sub,hu,mul_one]
  refine ⟨P,hp.trans_ne ha,?_⟩
  ext b c
  simp only [square,of_apply,hp]
  change (Y a a)⁻¹ * (Y a b * Y a c) = _
  rw [e,inv_mul_cancel_left₀ ha]

theorem square_of_direction (Y : Matrix Ix Ix K)
    (h : ∀ a b c d, Y a b * Y c d = Y a d * Y c b)
    {Z : Matrix Ix Ix K} (hz : Z ∈ squares K)
    (hm : Y - Z ∈ diffSpan K (squares K)) : Y ∈ squares K := by
  obtain ⟨X,hx⟩ := squares_direction_le K hm
  obtain ⟨P,hp,rfl⟩ := hz
  rw [eq_sub_iff_add_eq,square_symProd P hp,← add_assoc,← map_add] at hx
  apply square_of_equations _ h
  · intro a b
    rw [← hx,Matrix.add_apply,Matrix.add_apply,symPull_symm _ a b]
    congr 1
    simp [offset,and_comm,or_comm]

  · rw [← hx,Matrix.add_apply,Matrix.add_apply]
    simp [offset,symPull,ord]

end Two


namespace Two
variable {K : Type} [Field K]

def asMat (v : Ix → K) : M K := Matrix.of fun i j => v (i,j)

def rightChange (φ : M K ≃ₗ[K] M K) : Matrix Ix Ix K ≃ₗ[K] Matrix Ix Ix K where
  toFun X := Matrix.of fun a b => φ (asMat (X a)) b.1 b.2
  invFun X := Matrix.of fun a b => φ.symm (asMat (X a)) b.1 b.2
  left_inv X := by
    ext a b; change φ.symm (φ _) b.1 b.2 = _;rw [φ.symm_apply_apply];rfl
  right_inv X := by
    ext a b; change φ (φ.symm _) b.1 b.2 = _;rw [φ.apply_symm_apply];rfl
  map_add' X Y := by
    ext a b; change φ (asMat (X a) + asMat (Y a)) b.1 b.2 = _;rw [map_add];rfl
  map_smul' c X := by
    ext a b; change φ (c • asMat (X a)) b.1 b.2 = _;rw [map_smul];rfl

theorem rightChange_mul (φ : M K ≃ₗ[K] M K) (X : Matrix Ix Ix K) :
    rightChange φ X = X * rightChange φ 1 := by
  ext a b
  have he : asMat (X a) = ∑ i : Ix, X a i • asMat ((1 : Matrix Ix Ix K) i) := by
    ext i j
    simp [Matrix.sum_apply,asMat,Matrix.one_apply]
  change φ (asMat (X a)) b.1 b.2 = _
  rw [he,map_sum,Matrix.sum_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul];rfl)

theorem rightChange_rank (φ : M K ≃ₗ[K] M K) (X : Matrix Ix Ix K) :
    (rightChange φ X).rank = X.rank := by
  apply le_antisymm
  · rw [rightChange_mul]
    exact rank_mul_le_left _ _
  have e : rightChange φ.symm (rightChange φ X) = X := (rightChange φ).symm_apply_apply _
  nth_rw 1 [← e]
  rw [rightChange_mul φ.symm]
  exact rank_mul_le_left _ _

end Two

namespace Grid
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}
variable (g : Grid S I) (h : Grid S Iᶜ) (φ : M K ≃ₗ[K] M K)

def sample : Arr n K →ₗ[K] Matrix Ix Ix K where
  toFun x := (flat I x).submatrix g.pick h.pick
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def normalized : Arr n K →ₗ[K] Matrix Ix Ix K := (rightChange φ).toLinearMap.comp (g.sample h)

theorem normalized_rank_le (x : Arr n K) :
    (g.normalized h φ x).rank ≤ (flat I x).rank := by
  change (rightChange φ _).rank ≤ _
  rw [rightChange_rank]
  exact rank_submatrix_le _ _ _

theorem normalized_inj {x : Arr n K} (hx : x ∈ diffSpan K S)
    (hz : g.normalized h φ x = 0) : x = 0 := by
  have t : g.sample h x = 0 := (rightChange φ).injective (hz.trans (map_zero _).symm)
  apply g.cross_injective h hx
  ext a b
  exact congrArg (fun Y : Matrix Ix Ix K => Y (a.1,b.1) (a.2,b.2)) t

theorem normalized_dim :
    finrank K ((diffSpan K S).map (g.normalized h φ)) = finrank K (diffSpan K S) := by
  let L := (g.normalized h φ).domRestrict (diffSpan K S)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (g.normalized_inj h φ x.property hx)
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinj

end Grid

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)}

/-- Up to sampling the active two-spaces, translation, and a determinant
similitude on the second pair, the family lies in the normalized model. -/
def IsFour (S : Set (Arr n K)) : Prop :=
  ∃ I, DoubleSide S I ∧ DoubleSide S Iᶜ ∧
    ∃ (g : Grid S I) (h : Grid S Iᶜ) (D : Arr n K) (φ : M K ≃ₗ[K] M K),
    TensorCutCenter S I D ∧ Similitude φ ∧
      ∀ x ∈ S, g.normalized h φ (x-D) ∈ squares K

end IrreducibleTensorCenters
