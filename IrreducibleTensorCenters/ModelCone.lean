module

public import IrreducibleTensorCenters.MatrixSimple
public import IrreducibleTensorCenters.Tangent
public import IrreducibleTensorCenters.Closure

/-! # Rational points on the Segre cone and its affine chart -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Finset Function Module Submodule Tangent

variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [DecidableEq ι] [Field K]

def Cone (n : ι → ℕ) (K : Type) [Field K] : Set (Arr n K) := {x | IsSimple x}

namespace Cone

theorem zero : (0 : Arr n K) ∈ Cone n K :=
  (simple_iff _).mpr ⟨0,fun _ _ => 1,by simp⟩

theorem irred (K : Type) [Field K] [Infinite K] (n : ι → ℕ) :
    Irred id (Cone n K) := by
  let f (z : Option (Σ i, Fin (n i)) → K) (x : Word n) :=
    z none * ∏ i, z (some ⟨i,x i⟩)
  have e : Cone n K = f '' Set.univ := by
    ext w
    rw [Cone,Set.mem_ofPred_eq,simple_iff]
    constructor
    · rintro ⟨a,v,h⟩
      exact ⟨fun p => p.elim a (fun q => v q.1 q.2),Set.mem_univ _,funext fun x => (h x).symm⟩
    · rintro ⟨z,_,rfl⟩
      exact ⟨z none,fun i p => z (some ⟨i,p⟩),fun x => rfl⟩
  rw [e]
  apply (Irred.univ K _).image (F := f)
  intro x
  apply (PolyFn.var none).mul
  apply PolyFn.prod
  intro i _
  exact PolyFn.var (coord := (id : (Option (Σ i, Fin (n i)) → K) → Option (Σ i, Fin (n i)) → K)) (some ⟨i,x i⟩)

theorem closed (K : Type) [Field K] (n : ι → ℕ) :
    zClosure (Cone n K) = Cone n K := by
  have h : IsCenter (Cone n K) 0 := by
    intro x hx
    rw [sub_zero]; exact hx
  exact Set.Subset.antisymm (fun x hx => by simpa [Cone] using closure_center.mpr h x hx)
    (subset_zClosure _)

theorem single (x : Word n) : Pi.single x (1 : K) ∈ Cone n K := by
  apply (simple_iff _).mpr
  refine ⟨1,fun i p => if p = x i then 1 else 0,fun y => ?_⟩
  by_cases e : y = x
  · subst y; simp
  obtain ⟨i,ne⟩ := Function.ne_iff.mp e
  rw [Pi.single_eq_of_ne e,prod_eq_zero (mem_univ i) (by simp [ne]),mul_zero]

theorem span (K : Type) [Field K] (n : ι → ℕ) :
    diffSpan K (Cone n K) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← (Pi.basisFun K (Word n)).span_eq]
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  simp only [Pi.basisFun_apply]
  simpa using sub_mem_diffSpan K (single (K := K) x) (zero (n := n) (K := K))

abbrev Index (c : Word n) := Option (Letter c)

omit [DecidableEq ι] in
theorem card (c : Word n) : Fintype.card (Index c) = 1 + ∑ i, (n i - 1) := by
  rw [Fintype.card_option,Fintype.card_sigma,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_subtype_compl (fun p : Fin (n i) => p = c i),Fintype.card_fin]
  simp

def entry (c : Word n) (p : Index c) : Word n := p.elim c (atLetter c)

def norm (c : Word n) (z : Index c → K) : Factors n K :=
  fun i p => if h : p = c i then 1 else z (some ⟨i,p,h⟩)

def point (c : Word n) (z : Index c → K) (x : Word n) : K :=
  z none * product (norm c z) x

omit [DecidableEq ι] in
theorem poly (c : Word n) (x : Word n) :
    PolyFn id (fun z : Index c → K => point c z x) := by
  apply (PolyFn.var none).mul
  apply PolyFn.prod
  intro i _
  by_cases h : x i = c i
  · simpa only [norm,dite_eq_left h] using
      (PolyFn.const (coord := (id : (Index c → K) → Index c → K)) 1)
  · simpa only [id_eq,norm,dite_eq_right h] using
      (PolyFn.var (coord := (id : (Index c → K) → Index c → K)) (some ⟨i,x i,h⟩))

theorem mem (c : Word n) (z : Index c → K) : point c z ∈ Cone n K :=
  (simple_iff _).mpr ⟨z none,norm c z,fun _ => rfl⟩

omit [DecidableEq ι] in
theorem base (c : Word n) (z : Index c → K) : point c z c = z none := by
  simp [point,product,norm]

theorem represent (c : Word n) {w : Arr n K} (hw : w ∈ Cone n K) (hn : w c ≠ 0) :
    ∃ z, point c z = w := by
  obtain ⟨a,v,hv⟩ := (simple_iff w).mp hw
  have h0 : ∏ i, v i (c i) ≠ 0 := right_ne_zero_of_mul (hv c ▸ hn)
  let z : Index c → K := fun p => p.elim (w c) (fun q => v q.1 q.2.val / v q.1 (c q.1))
  have he (i : ι) (p : Fin (n i)) : norm c z i p = v i p / v i (c i) := by
    by_cases hi : p = c i
    · subst p; simp [norm,div_self (prod_ne_zero_iff.mp h0 i (mem_univ _))]
    · simp [norm,z,hi]
  refine ⟨z,funext fun x => ?_⟩
  change w c * (∏ i, norm c z i (x i)) = w x
  simp only [he,hv,prod_div_distrib]
  rw [mul_assoc,mul_div_cancel₀ _ h0]

theorem prescribe (c : Word n) (f : Index c → K) (hf : f none ≠ 0) :
    ∃ w ∈ Cone n K, w c ≠ 0 ∧ ∀ p, w (entry c p) = f p := by
  let z : Index c → K := fun p => p.elim (f none) (fun q => f (some q) / f none)
  refine ⟨point c z,mem c z,by rw [base]; exact hf,?_⟩
  rintro (_|⟨i,p,hp⟩)
  · exact base c z
  · have hh (j) : norm c z j (c j) = 1 := by simp [norm]
    change f none * product (norm c z) (update c i p) = _
    rw [product_update _ hh]
    simp [norm,hp,z]
    exact mul_div_cancel₀ _ hf

end Cone
end IrreducibleTensorCenters
