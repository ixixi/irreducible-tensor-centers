module

public import IrreducibleTensorCenters.ExtremalReading
public import IrreducibleTensorCenters.ModelCone

/-! # The invertible two-by-two witness in a full product block -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Finset Two Function

variable {ι K : Type} [Field K] [DecidableEq ι] [Fintype ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {i : ι} {x D : Arr n K}

namespace ProductReading
variable (R : ProductReading S i)

/-- The coordinates are the entries of u times those of P. -/
def outer {N : ℕ} (u : Fin N → K) (P : M K) : Matrix (Fin N) Ix K :=
  vecMulVec u (fun t : Ix => P t.1 t.2)

theorem outer_iff (hx : x ∈ diffSpan K S) :
    (flat {i} x).rank ≤ 1 ↔ ∃ u P, R.read x = outer u P := by
  rw [← R.rank_read hx]
  constructor
  · intro h
    obtain ⟨A,B,e⟩ := (rank_iff_product _ 1).mp h
    refine ⟨fun a => A a 0,Matrix.of fun b c => B 0 (b,c),?_⟩
    rw [← e]
    ext a b
    simp [outer,vecMulVec,mul_apply]
  · rintro ⟨u,P,e⟩
    rw [e]
    exact rank_vecMulVec_le _ _

theorem read_slice (a : Fin (univ.sup n)) (b c : Fin 2) :
    R.g.read (slice ({i} : Finset ι)ᶜ (R.a a) x) b c = R.read x a (b,c) := by
  change slice _ _ x (R.g.pick (b,c)) =
    flat {i} x (R.a a) (R.g.pick (b,c))
  change flat ({i} : Finset ι)ᶜ x _ _ = _
  rw [flat_compl]
  rfl

theorem simple_of_small (p : ProductShape S i) (hx : x ∈ diffSpan K S)
    (hi : (flat {i} x).rank ≤ 1) (hg : (flat {R.g.i} x).rank ≤ 1) : IsSimple x := by
  have gn : R.g.i ≠ i := by simpa using (mem_inter.mp R.g.hi).1
  obtain ⟨j,k,_,e,_,_⟩ := p.2.2
  have test (t) (ht : t ∈ active S) (ne : t ≠ i) : t = j ∨ t = k := by
    have a : t ∈ ({i} : Finset ι)ᶜ ∩ active S := mem_inter.mpr ⟨by simpa,ht⟩
    simpa [e] using a
  have gj := test _ (mem_inter.mp R.g.hi).2 gn
  apply simple_of_legs
  intro t
  by_cases ht : t ∈ active S
  · by_cases ti : t = i
    · exact ti.symm ▸ hi
    by_cases tg : t = R.g.i
    · rw [tg];exact hg
    have a := test t ht ti
    have h : (flat (({i} : Finset ι) ∪ {R.g.i}) x).rank ≤ 1 :=
      rank_one_union (by simp [gn.symm]) hi hg
    rw [← rank_transpose,← flat_compl] at h
    rw [rank_agree (B := (({i} : Finset ι) ∪ {R.g.i})ᶜ) hx ?_]
    · exact h
    intro u hu
    simp only [mem_singleton,mem_compl,mem_union]
    constructor
    · rintro rfl
      exact not_or.mpr ⟨ti,tg⟩
    · intro h
      have b := test u hu (not_or.mp h).1
      grind
  · have a := finrank_mono (show mCols (flat {t} x) ≤ cutSupport S {t}
        from mCols_le.mpr (fun b => slice_support hx _ b))
    rw [finrank_mCols] at a
    exact a.trans (Nat.le_of_not_lt (fun b => ht (mem_filter.mpr ⟨mem_univ _,b⟩)))

theorem rank_of_outer (hd : Detects S {i}) (hc : TensorCutCenter S {i} D)
    (hx : x ∈ S) {u : Fin (univ.sup n) → K} {P : M K}
    (e : R.read (x-D) = outer u P) (hu : u ≠ 0) (hp : P ≠ 0) :
    (flat {R.g.i} (x-D)).rank = P.rank := by
  obtain ⟨a,h⟩ := Function.ne_iff.mp hu
  change u a ≠ 0 at h
  have eq : R.g.read (slice ({i} : Finset ι)ᶜ (R.a a) (x-D)) = u a • P := by
    ext b c
    rw [R.read_slice,e];rfl
  have hn : slice ({i} : Finset ι)ᶜ (R.a a) (x-D) ≠ 0 := by
    intro hz
    rw [hz] at eq
    exact smul_ne_zero h hp eq.symm
  rw [← R.g.rank_slice hd.compl hc.compl hx _ hn,eq]
  exact rank_smul_of_mem_nonZeroDivisors P (mem_nonZeroDivisors_of_ne_zero h)

theorem witness_iff (p : ProductShape S i) (hh : finrank K (diffSpan K S) = 4 * univ.sup n)
    (hc : TensorCutCenter S {i} D) (hx : x ∈ S) (hw : x-D ∈ diffSpan K S) :
    ¬IsSimple (x-D) ↔ ∃ u P, R.read (x-D) = outer u P ∧ u ≠ 0 ∧ P.det ≠ 0 := by
  have hd := p.detection hh
  constructor
  · intro hn
    obtain ⟨u,P,e⟩ := (R.outer_iff hw).mp (hc x hx)
    have ne : R.read (x-D) ≠ 0 := by
      intro h
      have he := R.read_injective (a₁:=⟨_,hw⟩) (a₂:=0) (h.trans (map_zero R.restrict).symm)
      have hz : x-D = 0 := congrArg Subtype.val he
      exact hn (by rw [hz];exact Cone.zero)
    have hu : u ≠ 0 := by intro he; exact ne (by rw [e,he];ext; simp [outer,vecMulVec])
    have hp : P ≠ 0 := by intro he; exact ne (by rw [e,he];ext; simp [outer,vecMulVec])
    refine ⟨u,P,e,hu,?_⟩
    have h : 1 < (flat {R.g.i} (x-D)).rank :=
      lt_of_not_ge fun h => hn (R.simple_of_small p hw (hc x hx) h)
    rw [R.rank_of_outer hd hc hx e hu hp] at h
    apply ((Matrix.isUnit_iff_isUnit_det P).mp ?_).ne_zero
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    exact le_antisymm (rank_le_card_width _) (by rw [Fintype.card_fin]; exact h)
  · rintro ⟨u,P,e,hu,hp⟩ hs
    have h := hs {R.g.i}
    have ne : P ≠ 0 := by rintro rfl; simp at hp
    rw [R.rank_of_outer hd hc hx e hu ne,rank_of_det_ne_zero hp,Fintype.card_fin] at h
    omega

end ProductReading
end IrreducibleTensorCenters
