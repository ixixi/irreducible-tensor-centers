module

public import IrreducibleTensorCenters.RealizeThreeChart
public import IrreducibleTensorCenters.SupportDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! # The alternating chart has full affine span and no center -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.ThreeChart

open Matrix Module Submodule Chart Finset
variable {K : Type} [Field K]

def block (X : Mat K) : A K := fun w => X (w false) (w true)

def expo : Fin 10 → Fin 3 → ℕ :=
  ![![0,0,0],![1,0,0],![0,1,0],![1,1,0],![0,0,1],![2,0,0],![0,2,0],![0,0,2],![1,0,1],![0,1,1]]

def coef (K : Type) [Field K] : Fin 10 → K := ![1,0,0,-1,1,0,0,0,0,0]

def vectors (K : Type) [Field K] : Fin 10 → A K :=
  ![0,block !![0,0,0;0,0,-1;0,1,0],block !![0,0,1;0,0,0;-1,0,0],
    block !![0,-1,0;-1,0,0;0,0,-1],block !![0,-1,0;1,0,0;0,0,0],
    block !![0,0,0;0,1,0;0,0,0],block !![1,0,0;0,0,0;0,0,0],
    block !![0,-1,0;0,0,0;0,0,0],block !![0,0,0;0,0,0;0,1,0],
    block !![0,0,1;0,0,0;0,0,0]]

theorem cell_eq (w : Word shape) : w = cell (w false) (w true) := by
  funext i;cases i <;> rfl

theorem den (x : Fin 3 → K) : g x = ∑ i, power (expo i) x * coef K i := by
  simp [Fin.sum_univ_succ,power,expo,Fin.prod_univ_succ,coef,g]
  ring

theorem zero_den : g (0 : Fin 3 → K) ≠ 0 := by simp [g]

set_option maxHeartbeats 1400000 in
theorem rep (x : Fin 3 → K) (hx : g x ≠ 0) :
    g x • (point x - 0) = ∑ i, power (expo i) x • vectors K i := by
  funext w
  rw [cell_eq w]
  generalize w false = a
  generalize w true = b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_succ,power,expo,Fin.prod_univ_succ,vectors,cell,point,num,
      block,← mul_assoc,hx] <;> ring

theorem irred [Infinite K] : Irred id (family K) :=
  irred_chart expo (coef K) (vectors K) 0 g den ⟨0,zero_den⟩ point rep

set_option maxHeartbeats 2500000 in
theorem full_span [Infinite K] : diffSpan K (family K) = ⊤ := by
  have he : Function.Injective expo := by
    intro i j
    exact (by decide : ∀ i j, expo i = expo j → i = j) i j
  rw [family,span_chart expo he (coef K) (vectors K) 0 0 rfl one_ne_zero g den ⟨0,zero_den⟩ point rep]
  apply top_unique
  intro X _
  let y (i j : Fin 3) := X (cell i j)
  apply (mem_span_range_iff_exists_fun K).mpr
  refine ⟨![0,-y 1 2,-y 2 0,-y 2 2,y 1 0-y 2 2,y 1 1,y 0 0,
    2 * y 2 2-y 1 0-y 0 1,y 2 1+y 1 2,y 0 2+y 2 0],?_⟩
  funext w
  rw [cell_eq w]
  generalize w false = a
  generalize w true = b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ,vectors,cell,block,y] <;> ring!

theorem bound (x : A K) : (flat {false} x).rank = (read x).rank := by
  have e : flat {false} x = (read x).submatrix (fun a => a false) (fun a => a true) := by
    ext a b
    change x (splice {false} a b) = x (cell (a false) (b true))
    congr 1;funext i;cases i <;> rfl
  have f : read x = (flat {false} x).submatrix (fun i => cell i 0) (fun j => cell 0 j) := by
    rw [e];rfl
  exact le_antisymm (by rw [e];exact rank_submatrix_le _ _ _) (by rw [f];exact rank_submatrix_le _ _ _)

theorem right_den (v : Fin 3 → K) : (1 + C K * alt v).det = g v := by
  simp only [Matrix.det_fin_three,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_three]
  simp [alt,C,g]

theorem right_eq (v : Fin 3 → K) (hv : g v ≠ 0) :
    read (point v) * (1 + C K * alt v) = alt v := by
  have h : num v * (1 + C K * alt v) = g v • alt v := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [alt,num,C,g] <;> ring
  have e : read (point v) = (g v)⁻¹ • num v := rfl
  rw [e,Matrix.smul_mul,h,inv_smul_smul₀ hv]

/-- A linear change of coordinates on pairs of three-vectors. -/
def graph_shear (K : Type) [Field K] :
    ((Fin 3 → K) × (Fin 3 → K)) ≃ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) where
  toFun p := (p.1 + C K *ᵥ p.2,p.2)
  invFun p := (p.1 - C K *ᵥ p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [Matrix.mulVec_add,add_add_add_comm]
  map_smul' t p := by simp [Matrix.mulVec_smul,smul_add]

theorem graph_quadric {p v w : Fin 3 → K} (h : w = alt p *ᵥ v) :
    dotProduct v w = 0 := by
  rw [h]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,alt]
  ring

theorem graph_first {p v w : Fin 3 → K} (h : w = alt p *ᵥ v) :
    v + C K *ᵥ w = (1 + C K * alt p) *ᵥ v := by
  rw [h,add_mulVec,one_mulVec,mulVec_mulVec]

theorem graph_reverse {p : Fin 3 → K} (hp : g p ≠ 0) {u w : Fin 3 → K}
    (h : w = read (point p) *ᵥ u) : (1 + alt p * C K) *ᵥ w = alt p *ᵥ u := by
  rw [h,mulVec_mulVec,point_eq p hp]

theorem graph_iff {p : Fin 3 → K} (hp : g p ≠ 0) (v w : Fin 3 → K) :
    w = alt p *ᵥ v ↔ w = read (point p) *ᵥ (v + C K *ᵥ w) := by
  constructor
  · intro h
    rw [graph_first h,mulVec_mulVec,right_eq p hp]
    exact h
  · intro h
    have e := graph_reverse hp h
    rw [add_mulVec,one_mulVec,mulVec_add,mulVec_mulVec] at e
    exact add_right_cancel e

theorem graph_image_quadric {p : Fin 3 → K} (hp : g p ≠ 0) {u w : Fin 3 → K}
    (h : w = read (point p) *ᵥ u) : dotProduct (u - C K *ᵥ w) w = 0 := by
  apply graph_quadric (p := p)
  rw [graph_iff hp,sub_add_cancel]
  exact h

theorem chart_diff {u v : Fin 3 → K} (hu : g u ≠ 0) (hv : g v ≠ 0) :
    (1 + alt u * C K) * (read (point u) - read (point v)) * (1 + C K * alt v) =
      alt u - alt v := by
  rw [Matrix.mul_sub,Matrix.sub_mul,point_eq u hu,
      Matrix.mul_assoc (1 + _),right_eq v hv,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
  abel

theorem singular_rank_le {X : Mat K} (hz : X.det = 0) : X.rank ≤ 2 := by
  by_contra! h
  have he := le_antisymm X.rank_le_card_width (by rw [Fintype.card_fin]; exact h)
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr he))).ne_zero hz

theorem rank_diff {u v : Fin 3 → K} (hu : g u ≠ 0) (hv : g v ≠ 0) :
    (read (point u) - read (point v)).rank ≤ 2 := by
  have e : (alt u - alt v).det = 0 := by simp [alt,det_fin_three]; ring
  rw [← chart_diff hu hv,det_mul,det_mul,chart_den,right_den] at e
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hv)).resolve_left hu
  exact singular_rank_le hz

theorem condition (K : Type) [Field K] : ConditionB (family K) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ I
  have h : (flat {false} (point u - point v)).rank ≤ 2 := by
    rw [bound]
    exact rank_diff hu hv
  have he {X : A K} : (flat ∅ X).rank ≤ 2 := by
    have e : flat ∅ X = vecMulVec 1 X := by
      ext a b;simp [vecMulVec_apply,show splice ∅ a b = b by funext i;simp [splice]]
    rw [e];exact (rank_vecMulVec_le _ _).trans (by decide)
  rcases (by decide : ∀ I : Finset Bool, I = ∅ ∨ I = {false} ∨ Iᶜ = ∅ ∨ Iᶜ = {false}) I
    with t|t|t|t
  · rw [t];exact he
  · rw [t];exact h
  · rw [← rank_transpose,← flat_compl,t];exact he
  · rw [← rank_transpose,← flat_compl,t];exact h

/-- Deleting row and column i gives the square of the i-th parameter. -/
theorem alt_principal (v : Fin 3 → K) (i : Fin 3) :
    ((alt v).submatrix i.succAbove i.succAbove).det = v i ^ 2 := by
  fin_cases i <;> simp [Matrix.det_fin_two,alt,Fin.succAbove] <;> ring

theorem alt_ne_zero_iff {v : Fin 3 → K} : alt v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · rintro h rfl
    apply h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alt]
  · intro h e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have sq := alt_principal v i
    rw [e] at sq
    exact (pow_ne_zero 2 (show v i ≠ 0 from hi)) (by simpa using sq.symm)

theorem nonzero_principal {v : Fin 3 → K} (h : alt v ≠ 0) :
    ∃ i : Fin 3, ((alt v).submatrix i.succAbove i.succAbove).det = v i ^ 2 ∧
      v i ^ 2 ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (alt_ne_zero_iff.mp h)
  exact ⟨i,alt_principal v i,pow_ne_zero 2 hi⟩

theorem alt_rank {v : Fin 3 → K} (h : alt v ≠ 0) : (alt v).rank = 2 := by
  obtain ⟨i,e,ne⟩ := nonzero_principal h
  have le := rank_submatrix_le (alt v) i.succAbove i.succAbove
  rw [rank_of_det_ne_zero (e.trans_ne ne),Fintype.card_fin] at le
  exact le_antisymm (singular_rank_le (by simp [alt,Matrix.det_fin_three]; ring)) le

theorem rank_alt {v : Fin 3 → K} (hv : g v ≠ 0)
    (p : Fin 2 → Fin 3) (h : ((alt v).submatrix p p).det ≠ 0) :
    2 ≤ (read (point v)).rank := by
  have t := rank_submatrix_le (alt v) p p
  rw [rank_of_det_ne_zero h,Fintype.card_fin] at t
  exact t.trans (by rw [← right_eq v hv];exact rank_mul_le_left _ _)

theorem read_zero : read (point (0 : Fin 3 → K)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [read,point,cell,num]

theorem point_rank {v : Fin 3 → K} (hv : g v ≠ 0) (h : alt v ≠ 0) :
    (read (point v)).rank = 2 := by
  obtain ⟨i,e,ne⟩ := nonzero_principal h
  refine le_antisymm ?_ (rank_alt hv i.succAbove (e.trans_ne ne))
  simpa only [read_zero,sub_zero] using rank_diff hv zero_den

theorem point_columns {v : Fin 3 → K} (hv : g v ≠ 0) :
    mCols (read (point v)) = mCols (alt v) := by
  rw [← right_eq v hv]
  symm
  apply eq_of_le_of_finrank_le
  · unfold mCols
    rw [← Matrix.range_mulVecLin,← Matrix.range_mulVecLin,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [finrank_mCols,finrank_mCols,rank_mul_eq_left_of_det_ne_zero _ _ ((right_den v).trans_ne hv)]

theorem point_plane {v : Fin 3 → K} (hv : g v ≠ 0)
    (ha : 2 ≤ (read (point v)).rank) (i : Fin 3) (hi : ∀ j, alt v i j = 0) :
    mCols (read (point v)) = LinearMap.ker (LinearMap.proj i : (Fin 3 → K) →ₗ[K] K) := by
  apply eq_of_le_of_finrank_le
  · rw [point_columns hv]
    exact mCols_le.mpr hi
  let f := (LinearMap.proj i : (Fin 3 → K) →ₗ[K] K)
  have hs : Function.Surjective f := fun t => ⟨fun _ => t,rfl⟩
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at e
  rw [finrank_mCols]
  change finrank K (LinearMap.ker f) ≤ _
  omega

theorem vanish_row {H : Mat K} (hH : H.rank ≤ 1) {v : Fin 3 → K} (hv : g v ≠ 0)
    (ha : 2 ≤ (read (point v)).rank) (he : (H - read (point v)).rank ≤ 1)
    (i : Fin 3) (hi : ∀ j, alt v i j = 0) (j : Fin 3) : H i j = 0 := by
  have le := (inside_of_rank_two ha hH he).1
  rw [point_plane hv ha i hi] at le
  exact le (col_mem_mCols H j)

theorem no_center [Infinite K] : ¬ ∃ D, IsCenter (family K) D := by
  classical
  rintro ⟨D,hD⟩
  let H := read D
  have h (v : Fin 3 → K) (hv : g v ≠ 0) :
      (H - read (point v)).rank ≤ 1 := by
    have t := hD _ (show point v ∈ family K from ⟨_,hv,rfl⟩) {false}
    rw [bound] at t
    have hx : (read (point v)-H).rank ≤ 1 := t
    rw [← finrank_mCols] at hx ⊢
    refine le_trans (finrank_mono (mCols_le.mpr ?_)) hx
    intro j
    have e : (H-read (point v)).col j = -(read (point v)-H).col j := by
      funext i; simp [Matrix.col]
    rw [e]
    exact neg_mem (col_mem_mCols _ _)
  have hH : H.rank ≤ 1 := by
    simpa only [read_zero,sub_zero] using h _ zero_den
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,-1} : Finset K)
  have ⟨ht₀,ht₁⟩ : t ≠ 0 ∧ t ≠ -1 := by simpa using ht
  have h₁ : g (![1,0,0] : Fin 3 → K) ≠ 0 := by simp [g]
  have h₂ : g (![0,1,0] : Fin 3 → K) ≠ 0 := by simp [g]
  have h₃ : g (![0,0,t] : Fin 3 → K) ≠ 0 := by
    simpa [g,add_comm] using (show t + 1 ≠ 0 from by simpa using (sub_ne_zero.mpr ht₁))
  have a := (point_rank h₁ (alt_ne_zero_iff.mpr (Function.ne_iff.mpr ⟨0,one_ne_zero⟩))).ge
  have b := (point_rank h₂ (alt_ne_zero_iff.mpr (Function.ne_iff.mpr ⟨1,one_ne_zero⟩))).ge
  have c := (point_rank h₃ (alt_ne_zero_iff.mpr (Function.ne_iff.mpr ⟨2,ht₀⟩))).ge
  have eq : H = 0 := by
    ext i j
    fin_cases i
    · exact vanish_row hH h₁ a (h _ h₁) 0 (by intro k;fin_cases k <;> simp [alt]) j
    · exact vanish_row hH h₂ b (h _ h₂) 1 (by intro k;fin_cases k <;> simp [alt]) j
    · exact vanish_row hH h₃ c (h _ h₃) 2 (by intro k;fin_cases k <;> simp [alt]) j
  have l := hD _ (show point ![1,0,0] ∈ family K from ⟨_,h₁,rfl⟩) {false}
  rw [bound] at l
  change (read (point ![1,0,0])-H).rank ≤ 1 at l
  rw [eq,sub_zero] at l
  omega

theorem realize_three_three (K : Type) [Field K] [Infinite K] :
    Candidate (family K) ∧ Detects (family K) {false} ∧
      (∀ i, legDim (family K) i = 3) ∧ finrank K (diffSpan K (family K)) = 9 := by
  have hd : Detects (family K) {false} := by
    refine ⟨block 1,by rw [full_span];exact mem_top,?_⟩
    rw [bound,show read (block (1 : Mat K)) = 1 from rfl,rank_one,Fintype.card_fin]
  refine ⟨⟨irred,condition K,no_center⟩,hd,?_,?_⟩
  · intro i
    apply le_antisymm (legDim_le _ _)
    cases i
    · exact hd.support
    · have e := hd.compl.support
      rw [show ({false} : Finset Bool)ᶜ = {true} by decide] at e
      exact e
  · rw [full_span,finrank_top,finrank_pi]
    decide

end IrreducibleTensorCenters.ThreeChart
