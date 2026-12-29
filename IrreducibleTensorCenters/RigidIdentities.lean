module

public import IrreducibleTensorCenters.SevenEight
public import IrreducibleTensorCenters.RigidSubfamily
public import IrreducibleTensorCenters.Closure
import Mathlib.Tactic.LinearCombination

/-! # Equations, the symmetric direction space, and the dimension-eight subfamily -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Matrix Module Submodule Two
variable {K : Type} [Field K]

namespace Two

def shear (K : Type) [Field K] : M K ≃ₗ[K] M K where
  toFun P := !![P 0 0 + P 1 1,P 0 1;P 1 0,P 1 1]
  invFun P := !![P 0 0 - P 1 1,P 0 1;P 1 0,P 1 1]
  map_add' P Q := by ext i j;fin_cases i <;> fin_cases j <;> simp;ring
  map_smul' a P := by ext i j;fin_cases i <;> fin_cases j <;> simp [mul_add]
  left_inv P := by ext i j;fin_cases i <;> fin_cases j <;> simp
  right_inv P := by ext i j;fin_cases i <;> fin_cases j <;> simp

theorem det_shear (P : M K) : (shear K P).det = P.det + P 1 1 ^ 2 := by
  simp [shear,det_fin_two]
  ring

theorem polar_shear [CharP K 2] (P Q : M K) :
    detPolar (shear K P) (shear K Q) = detPolar P Q := by
  have h : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  simp only [detPolar,← map_add,det_shear,Matrix.add_apply]
  linear_combination P 1 1 * Q 1 1 * h

theorem shear_obstruction [CharP K 2] :
    (∀ P Q : M K, detPolar (shear K P) (shear K Q) = detPolar P Q) ∧
      ¬ Similitude (shear K) := by
  refine ⟨polar_shear,?_⟩
  rintro ⟨c,_,h⟩
  have e := h !![0,0;0,1]
  rw [det_shear] at e
  simp [det_fin_two] at e

theorem squares_iff (Y : Matrix Ix Ix K) :
    Y ∈ squares K ↔ (∀ a b, Y a b = Y b a) ∧ Y.rank ≤ 1 ∧
      Y (0,0) (1,1) - Y (0,1) (1,0) = 1 := by
  constructor
  · rintro ⟨P,hp,rfl⟩
    refine ⟨fun a b => by simp [square,mul_comm],?_,?_⟩
    · rw [rank_le_iff_minors]
      intro a b
      rw [det_fin_two]
      simp only [square,submatrix_apply,of_apply]
      ring
    · simp only [square,of_apply]
      rw [← mul_sub,← det_fin_two,inv_mul_cancel₀ hp]
  · rintro ⟨hs,hr,hu⟩
    refine square_of_equations _ ?_ hs hu
    intro a b c d
    have t := (rank_le_iff_minors _ 1).mp hr ![a,c] ![b,d]
    rw [det_fin_two,sub_eq_zero] at t
    exact t

def symPairs (K : Type) [Field K] : Set (Matrix Ix Ix K) :=
  {Y | ∃ A B : M K, A.transpose = A ∧ B.transpose = B ∧
    ∀ a b, Y a b = A a.1 b.1 * B a.2 b.2}

theorem symPull_span (K : Type) [Field K] :
    LinearMap.range symPull = span K (symPairs K) := by
  apply le_antisymm
  · rintro _ ⟨X,rfl⟩
    let H (i : Fin 3) : M K := Matrix.of fun a b => if ord a b = i then 1 else 0
    have hH (i) : (H i).transpose = H i := by
      ext a b
      have eq : ord b a = ord a b := Fin.ext (Nat.add_comm _ _)
      simp [H,eq]
    let Y (i j : Fin 3) : Matrix Ix Ix K :=
      Matrix.of fun a b => H i a.1 b.1 * H j a.2 b.2
    have e : symPull X = ∑ i, ∑ j, X i j • Y i j := by
      ext a b
      simp [symPull,Y,H,Matrix.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      smul_mem _ _ (subset_span ⟨H i,H j,hH i,hH j,fun _ _ => rfl⟩)
  · apply span_le.mpr
    rintro Y ⟨A,B,hA,hB,hY⟩
    let c (P : M K) : Fin 3 → K := ![P 0 0,P 0 1,P 1 1]
    have hc (P : M K) (hp : P.transpose = P) (a b : Fin 2) :
        c P (ord a b) = P a b := by
      have t : P 0 1 = P 1 0 := congrArg (fun X : M K => X 1 0) hp
      fin_cases a <;> fin_cases b <;> first | rfl | exact t
    refine ⟨Matrix.of (fun i j => c A i * c B j),?_⟩
    ext a b
    change c A (ord a.1 b.1) * c B (ord a.2 b.2) = _
    rw [hc A hA,hc B hB,hY]

theorem symPull_dim (K : Type) [Field K] :
    finrank K (span K (symPairs K)) = 9 := by
  have hinj : Function.Injective (symPull (K := K)) := by
    let s (a : Fin 3) : Ix := ![(0,0),(0,1),(1,1)] a
    have hs (a : Fin 3) : ord (s a).1 (s a).2 = a := by fin_cases a <;> rfl
    intro X Y e
    ext i j
    have t := congrArg (fun Z : Matrix Ix Ix K => Z ((s i).1,(s j).1) ((s i).2,(s j).2)) e
    simpa [symPull,hs] using t
  rw [← symPull_span,LinearMap.finrank_range_of_inj hinj]
  simp [finrank_matrix]

end Two
namespace FourChart

def unpack (x : A K) : Matrix Ix Ix K :=
  Matrix.of fun a b => x (cell a.1 a.2 b.1 b.2)

theorem model_iff (x : A K) :
    x ∈ model K ↔ (∀ a b, unpack x a b = unpack x b a) ∧
      (unpack x).rank ≤ 1 ∧ unpack x (0,0) (1,1) - unpack x (0,1) (1,0) = 1 := by
  rw [← squares_iff]
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact hY
  · intro h
    refine ⟨unpack x,h,?_⟩
    funext w
    exact congrArg x (cell_eq w).symm

theorem model_closed (K : Type) [Field K] : zClosure (model K) = model K := by
  apply Set.Subset.antisymm _ (subset_zClosure _)
  intro x hx
  have h (a b) : PolyFn id (fun y : A K => unpack y a b) := .var _
  rw [model_iff]
  refine ⟨fun a b => sub_eq_zero.mp ?_,?_,sub_eq_zero.mp ?_⟩
  · exact hx _ ((h a b).sub (h b a)) fun y hy => sub_eq_zero.mpr (((model_iff _).mp hy).1 a b)
  · exact rank_on_closure (M := unpack) h (fun y hy => ((model_iff _).mp hy).2.1) x hx
  · exact hx _ (((h _ _).sub (h _ _)).sub (.const 1)) fun y hy =>
      sub_eq_zero.mpr ((model_iff _).mp hy).2.2

namespace Eight

theorem point_pack (v : Fin 2 → K) : point v = pack (square (P v)) := by
  have e : (P v).det = f v := by simp [P,f,det_fin_two]
  rw [pack_square,e]
  rfl

theorem family_subset_model (K : Type) [Field K] : family K ⊆ model K := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨square (P v),⟨P v,by simpa [P,det_fin_two,f] using (show f v ≠ 0 from hv),rfl⟩,
    (point_pack v).symm⟩

theorem eight_model [Infinite K] :
    family K ⊆ model K ∧ Candidate (family K) ∧ Detects (family K) cut ∧
      (active (family K)).card = 4 ∧ finrank K (diffSpan K (family K)) = 8 ∧ IsFour (family K) :=
  ⟨family_subset_model _,eight_boundary⟩

end Eight
end FourChart
end IrreducibleTensorCenters
