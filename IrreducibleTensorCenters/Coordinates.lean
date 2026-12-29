module

public import IrreducibleTensorCenters.Preliminaries
public import IrreducibleTensorCenters.Exception

/-! # Ordinary and redundant coordinate systems for cuts -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset
variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I : Finset ι}

abbrev Part (n : ι → ℕ) (I : Finset ι) := (i : ↥I) → Fin (n i)

def part (I : Finset ι) (a : Word n) : Part n I := fun i => a i.val

def assemble (I : Finset ι) (a : Part n I) (b : Part n Iᶜ) : Word n :=
  fun i => if h : i ∈ I then a ⟨i,h⟩ else b ⟨i,mem_compl.mpr h⟩

theorem assemble_part (I : Finset ι) (a b : Word n) :
    assemble I (part I a) (part Iᶜ b) = splice I a b := by
  funext i
  by_cases h : i ∈ I <;> simp [assemble,part,splice,h]

@[simp] theorem part_assemble_left (I : Finset ι) (a : Part n I) (b : Part n Iᶜ) :
    part I (assemble I a b) = a := by
  funext i
  simp [part,assemble,i.property]

@[simp] theorem part_assemble_right (I : Finset ι) (a : Part n I) (b : Part n Iᶜ) :
    part Iᶜ (assemble I a b) = b := by
  funext i
  simp [part,assemble,mem_compl.mp i.property]

def compactFlat (I : Finset ι) (x : Arr n K) : Matrix (Part n I) (Part n Iᶜ) K :=
  Matrix.of fun a b => x (assemble I a b)

theorem rank_compact (I : Finset ι) (x : Arr n K) :
    (compactFlat I x).rank = (flat I x).rank := by
  by_cases h : Nonempty (Word n)
  · obtain ⟨z⟩ := h
    let a (v : Part n I) := assemble I v (part Iᶜ z)
    let b (v : Part n Iᶜ) := assemble I (part I z) v
    have h₁ : flat I x = (compactFlat I x).submatrix (part I) (part Iᶜ) := by
      ext i j
      simp [compactFlat,assemble_part]
    have h₂ : compactFlat I x = (flat I x).submatrix a b := by
      ext i j
      simp only [h₁,submatrix_apply,a,b,part_assemble_left,part_assemble_right]
    exact le_antisymm (h₂ ▸ rank_submatrix_le (flat I x) a b)
      (h₁ ▸ rank_submatrix_le (compactFlat I x) (part I) (part Iᶜ))
  · have e : compactFlat I x = 0 := Matrix.ext fun a b => (h ⟨assemble I a b⟩).elim
    have e' : flat I x = 0 := Matrix.ext fun a _ => (h ⟨a⟩).elim
    rw [e,e',rank_zero,rank_zero]

def compactSupport (S : Set (Arr n K)) (I : Finset ι) : Submodule K (Part n I → K) :=
  span K {u | ∃ z ∈ diffSpan K S, ∃ b, (compactFlat I z).col b = u}

theorem dim_compact (I : Finset ι) (S : Set (Arr n K)) :
    finrank K (compactSupport S I) = finrank K (cutSupport S I) := by
  by_cases h : Nonempty (Word n)
  · obtain ⟨z⟩ := h
    let L : (Part n I → K) →ₗ[K] Arr n K :=
      { toFun := fun u a => u (part I a)
        map_add' := by intros;rfl
        map_smul' := by intros;rfl }
    have hi : Function.Injective L := by
      intro u v e
      funext a
      have t := congrFun e (assemble I a (part Iᶜ z))
      simpa [L] using t
    have eq : (compactSupport S I).map L = cutSupport S I := by
      unfold compactSupport cutSupport matrixLeft
      rw [Submodule.map_span,diffSpan_flat]
      congr 1
      ext t
      constructor
      · rintro ⟨_,⟨x,hx,b,rfl⟩,rfl⟩
        refine ⟨flat I x,⟨x,hx,rfl⟩,assemble I (part I z) b,?_⟩
        funext a
        change x (splice I a _) = x (assemble I (part I a) b)
        rw [← assemble_part,part_assemble_right]
      · rintro ⟨_,⟨x,hx,rfl⟩,b,rfl⟩
        refine ⟨_,⟨x,hx,part Iᶜ b,rfl⟩,?_⟩
        funext a
        change x (assemble I (part I a) (part Iᶜ b)) = x (splice I a b)
        rw [assemble_part]
    rw [← eq]
    exact (equivMapOfInjective L hi _).finrank_eq
  · have e : compactSupport S I ≤ ⊥ := by
      apply span_le.mpr
      rintro _ ⟨x,_,b,rfl⟩
      exact show (compactFlat I x).col b = 0 from funext fun a => (h ⟨assemble I a b⟩).elim
    have e' : cutSupport S I ≤ ⊥ := (cutSupport_le).mpr (fun _ _ b => (h ⟨b⟩).elim)
    rw [le_bot_iff.mp e,le_bot_iff.mp e',finrank_bot,finrank_bot]

theorem single_double_bound (hl : SingleSide S I) (hr : DoubleSide S Iᶜ) :
    ∃ i, I ∩ active S = {i} ∧ 3 ≤ legDim S i ∧ finrank K (diffSpan K S) ≤ 4 * legDim S i := by
  obtain ⟨i,he,hd,hi⟩ := hl
  refine ⟨i,he,hi,?_⟩
  rw [hd,Nat.mul_comm]
  exact (diffSpan_dim_le S I).trans (Nat.mul_le_mul_left _ hr.dim)

end IrreducibleTensorCenters
