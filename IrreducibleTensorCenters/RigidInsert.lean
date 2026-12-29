module

public import IrreducibleTensorCenters.RigidInterpolation

/-! # Evaluating the four-slot insertion on a product of two matrices -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.FourChart
open Finset Matrix Module Submodule Two
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)}

theorem col_mul {m : Type} {A : Matrix m (Fin 2) K} {B : M K}
    (ha : LinearIndependent K A.col) (hb : B.det ≠ 0) :
    LinearIndependent K (A * B).col := by
  have h : LinearIndependent K B.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (isUnit_iff_ne_zero.mpr hb))
  rw [← Matrix.mulVec_injective_iff] at ha h ⊢
  intro x y he
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at he
  exact h (ha he)

def cellEquiv : Ix × Ix ≃ Word shape where
  toFun := fun z => cell z.1.1 z.1.2 z.2.1 z.2.2
  invFun := fun z => ((z 0,z 1),(z 2,z 3))
  left_inv _ := rfl
  right_inv z := (cell_eq z).symm

theorem eval_pair {m r : Type} (A : Matrix m (Fin 2) K) (B : Matrix r (Fin 2) K)
    (P : M K) (s : m) (t : r) :
    (A * P * B.transpose) s t = ∑ a : Ix, A s a.1 * B t a.2 * P a.1 a.2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply,transpose_apply,sum_mul]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

variable {i j k l : ι}

/-- Specify the four ambient matrices separately. The other axes receive the fixed vectors. -/
theorem insert_pair (p : Grid.Pivot S) (he : active S = {i,j,k,l})
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    {A : Matrix (Fin (n i)) (Fin 2) K} {B : Matrix (Fin (n j)) (Fin 2) K}
    {C : Matrix (Fin (n k)) (Fin 2) K} {D : Matrix (Fin (n l)) (Fin 2) K}
    (ha : LinearIndependent K A.col) (hb : LinearIndependent K B.col)
    (hc : LinearIndependent K C.col) (hd : LinearIndependent K D.col) :
    ∃ (e : Fin 4 ↪ ι) (L : (a : ι) → Matrix (Fin (n a)) (Fin 2) K),
      (∀ a ∈ Set.range e, LinearIndependent K (L a).col) ∧
      (∀ a ∉ Set.range e, (L a).col 0 ≠ 0) ∧
      ∀ (P Q : M K) (y : Word n),
        insertAxes e L (pair P Q) y = p.fixed (active S)ᶜ y *
          (A * P * B.transpose) (y i) (y j) * (C * Q * D.transpose) (y k) (y l) := by
  have inj : Function.Injective (![i,j,k,l] : Fin 4 → ι) := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (ij h).elim | exact (ik h).elim | exact (il h).elim
            | exact (jk h).elim | exact (jl h).elim | exact (kl h).elim
            | exact (ij.symm h).elim | exact (ik.symm h).elim | exact (il.symm h).elim
            | exact (jk.symm h).elim | exact (jl.symm h).elim | exact (kl.symm h).elim
  let e : Fin 4 ↪ ι := ⟨![i,j,k,l],inj⟩
  have eh (a : ι) : a ∈ Set.range e ↔ a ∈ active S := by
    rw [he,mem_insert,mem_insert,mem_insert,mem_singleton]
    constructor
    · rintro ⟨z,rfl⟩
      fin_cases z
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  let V : (a : ι) → Matrix (Fin (n a)) (Fin 2) K := fun a => Matrix.of fun t _ => p.v a t
  let L := Function.update (Function.update (Function.update (Function.update V l D) k C) j B) i A
  have hi : L i = A := by simp [L]
  have hj : L j = B := by simp [L,ij.symm]
  have hk : L k = C := by simp [L,ik.symm,jk.symm]
  have hl : L l = D := by simp [L,il.symm,jl.symm,kl.symm]
  have off (a : ι) (h : a ∉ active S) : L a = V a := by
    simp only [he,mem_insert,mem_singleton,not_or] at h
    simp [L,h.1,h.2.1,h.2.2.1,h.2.2.2]
  refine ⟨e,L,?_,?_,?_⟩
  · intro a h
    rw [eh,he,mem_insert,mem_insert,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h
    · rw [h,hi];exact ha
    · rw [h,hj];exact hb
    · rw [h,hk];exact hc
    · rw [h,hl];exact hd
  · intro a h
    rw [off a (mt (eh a).mpr h)]
    exact p.v_ne a
  intro P Q y
  have prod (z : Word shape) :
      ∏ a, L a (y a) (slot e z a) = p.fixed (active S)ᶜ y *
      (A (y i) (z 0) * B (y j) (z 1)) * (C (y k) (z 2) * D (y l) (z 3)) := by
    rw [← prod_mul_prod_compl (active S)]
    have t : (∏ a ∈ (active S)ᶜ, L a (y a) (slot e z a)) = p.fixed (active S)ᶜ y := by
      apply prod_congr rfl
      intro a ha
      rw [off a (mem_compl.mp ha)]
      rfl
    have si : slot e z i = z 0 := slot_apply e z 0
    have sj : slot e z j = z 1 := slot_apply e z 1
    have sk : slot e z k = z 2 := slot_apply e z 2
    have sl : slot e z l = z 3 := slot_apply e z 3
    rw [t,he,prod_insert (by simp [ij,ik,il]),prod_insert (by simp [jk,jl]),
      prod_insert (by simp [kl]),prod_singleton,hi,hj,hk,hl,si,sj,sk,sl]
    ring
  change (∑ z, (∏ a, L a (y a) (slot e z a)) * pair P Q z) = _
  rw [← Equiv.sum_comp cellEquiv,Fintype.sum_prod_type,eval_pair,eval_pair]
  simp only [prod,mul_sum,sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  change p.fixed (active S)ᶜ y * (A (y i) a.1 * B (y j) a.2) * (C (y k) b.1 * D (y l) b.2) *
    (P a.1 a.2 * Q b.1 b.2) = _
  ring

end IrreducibleTensorCenters.FourChart
