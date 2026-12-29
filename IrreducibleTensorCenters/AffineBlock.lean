module

public import IrreducibleTensorCenters.AffineBinary

/-! # Restricting centers to the chosen four-axis block -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters.Binary

open Matrix Two Finset Module

variable {ι K : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι] [Field K]
  [∀ i, NeZero (n i)] (i j k l : ι) (hn : ∀ r, 2 ≤ n r)

private def pair (a : Ix) : Word n :=
  Function.update (Pi.single i (Fin.castLE (hn i) a.1)) j (Fin.castLE (hn j) a.2)

private def cell (a b : Ix) : Word n :=
  splice {i,j} (pair i j hn a) (pair k l hn b)

private def restrictBlock : Arr n K →ₗ[K] Matrix Ix Ix K where
  toFun u := Matrix.of fun a b => u (cell i j k l hn a b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
private theorem cell_off (a b : Ix) (r : ι) (ri : r ≠ i) (rj : r ≠ j)
    (rk : r ≠ k) (rl : r ≠ l) : cell i j k l hn a b r = 0 := by
  simp [cell,splice,pair,ri,rj,rk,rl]

variable (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
include hn ij ik il jk jl kl

omit [Fintype ι] in
private theorem coordinates (a b : Ix) :
    cell i j k l hn a b i = Fin.castLE (hn i) a.1 ∧
    cell i j k l hn a b j = Fin.castLE (hn j) a.2 ∧
    cell i j k l hn a b k = Fin.castLE (hn k) b.1 ∧
    cell i j k l hn a b l = Fin.castLE (hn l) b.2 := by
  simp [cell,splice,pair,ij,ik.symm,il.symm,jk.symm,jl.symm,kl]

omit [Fintype ι] in
private theorem restrict_point (P : M K) :
    restrictBlock i j k l hn (point i j k l P) = square P := by
  ext a b
  change point i j k l P (cell i j k l hn a b) = _
  obtain ⟨p,q,r,s⟩ := coordinates i j k l hn ij ik il jk jl kl a b
  have h : Box.valid (accept i j k l) (cell i j k l hn a b) := by
    intro m
    by_cases mi : m = i
    · subst m; simp [accept,p]; omega
    by_cases mj : m = j
    · subst m; simp [accept,q]; omega
    by_cases mk : m = k
    · subst m; simp [accept,r]; omega
    by_cases ml : m = l
    · subst m; simp [accept,s]; omega
    simp [accept,cell_off i j k l hn a b m mi mj mk ml]
  have get (t : Fin 2) : (if t = 0 then 0 else (1 : Fin 2)) = t := by fin_cases t <;> rfl
  simp [point,h,bit,p,q,r,s,get]

omit [Fintype ι] in
private theorem restrict_family : restrictBlock i j k l hn '' family i j k l n K = squares K := by
  unfold family squares
  rw [Set.image_image]
  simp only [restrict_point i j k l hn ij ik il jk jl kl]

theorem lower (hs : 9 ≤ finrank K (diffSpan K (squares K))) :
    9 ≤ finrank K (diffSpan K (family i j k l n K)) := by
  rw [← restrict_family i j k l hn ij ik il jk jl kl, diffSpan_image] at hs
  exact hs.trans (Submodule.finrank_map_le _ _)

theorem detects (hs : (1 : Matrix Ix Ix K) ∈ diffSpan K (squares K)) :
    Detects (family i j k l n K) {i,j} := by
  rw [← restrict_family i j k l hn ij ik il jk jl kl,diffSpan_image] at hs
  obtain ⟨x,hx,he⟩ := hs
  refine ⟨x,hx,?_⟩
  have h : (restrictBlock i j k l hn x).rank ≤ (flat {i,j} x).rank :=
    rank_submatrix_le (flat {i,j} x) (pair i j hn) (pair k l hn)
  rw [he,rank_one,show Fintype.card Ix = 4 by decide] at h
  omega

private theorem restrict_center {D : Arr n K} (hc : IsCenter (family i j k l n K) D)
    (hs : (1 : Matrix Ix Ix K) ∈ diffSpan K (squares K)) :
    restrictBlock i j k l hn D = 0 := by
  apply matrixCenter_unique (S := squares K)
  · refine ⟨1,hs,?_⟩
    simp [rank_one,Ix]
  · rw [← restrict_family i j k l hn ij ik il jk jl kl]
    rintro _ ⟨x,hx,rfl⟩
    rw [← map_sub]
    exact (((flat {i,j} (x-D)).rank_submatrix_le (pair i j hn) (pair k l hn))).trans
      (hc x hx {i,j})
  · rintro _ ⟨P,_,rfl⟩
    rw [sub_zero]
    exact square_rank P

omit [Fintype ι] in
private theorem crossed_cell (a b : Fin 2) :
    splice {i} (pair i j hn (a,0)) (pair i j hn (0,b)) =
      cell i j k l hn (a,b) (0,0) := by
  obtain ⟨p,q,r,s⟩ := coordinates i j k l hn ij ik il jk jl kl (a,b) (0,0)
  funext m
  by_cases mi : m = i
  · subst m; simp [splice,pair,ij,p]
  by_cases mj : m = j
  · subst m; simp [splice,pair,ij.symm,q]
  by_cases mk : m = k
  · subst m; simp [splice,pair,mi,mj,r]; rfl
  by_cases ml : m = l
  · subst m; simp [splice,pair,mi,mj,s]; rfl
  simp [splice,pair,mi,mj,cell_off i j k l hn (a,b) (0,0) m mi mj mk ml]

theorem no_center (hs : (1 : Matrix Ix Ix K) ∈ diffSpan K (squares K)) :
    ¬ ∃ D, IsCenter (family i j k l n K) D := by
  rintro ⟨D,hD⟩
  let X : Arr n K := point i j k l (1 : M K)
  have hx : X ∈ family i j k l n K := ⟨1,by simp,rfl⟩
  have hz := restrict_center i j k l hn ij ik il jk jl kl hD hs
  have e : restrictBlock i j k l hn (X-D) = square (1 : M K) := by
    rw [map_sub,hz,sub_zero]
    exact restrict_point i j k l hn ij ik il jk jl kl _
  let y (a : Fin 2) := pair i j hn (a,0)
  let z (a : Fin 2) := pair i j hn (0,a)
  have he : (flat {i} (X-D)).submatrix y z = (1 : M K) := by
    ext a b
    rw [submatrix_apply,flat_apply]
    unfold y z
    rw [crossed_cell i j k l hn ij ik il jk jl kl]
    change restrictBlock i j k l hn (X-D) (a,b) (0,0) = _
    rw [e]
    simp [square]
  have ht := ((flat {i} (X-D)).rank_submatrix_le y z).trans (hD X hx {i})
  rw [he,rank_one,Fintype.card_fin] at ht
  omega

end IrreducibleTensorCenters.Binary

namespace IrreducibleTensorCenters

open Module Two Finset

variable {ι : Type} {n : ι → ℕ} [DecidableEq ι] [Fintype ι]

theorem four_block (K : Type) [Field K] [Infinite K] (hd : 4 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) (hs : 9 ≤ finrank K (diffSpan K (squares K)))
    (he : (1 : Matrix Ix Ix K) ∈ diffSpan K (squares K)) :
    ∃ S : Set (Arr n K), Candidate S ∧ 9 ≤ finrank K (diffSpan K S) := by
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card ι by simpa using hd)
  have ij : f 0 ≠ f 1 := f.injective.ne (by decide)
  have ik : f 0 ≠ f 2 := f.injective.ne (by decide)
  have il : f 0 ≠ f 3 := f.injective.ne (by decide)
  have jk : f 1 ≠ f 2 := f.injective.ne (by decide)
  have jl : f 1 ≠ f 3 := f.injective.ne (by decide)
  have kl : f 2 ≠ f 3 := f.injective.ne (by decide)
  exact ⟨Binary.family (f 0) (f 1) (f 2) (f 3) n K,
    ⟨Binary.irred _ _ _ _, Binary.cond _ _ _ _ hn,
      Binary.no_center _ _ _ _ hn ij ik il jk jl kl he⟩,
    Binary.lower _ _ _ _ hn ij ik il jk jl kl hs⟩

theorem four_example_high (K : Type) [Field K] [Infinite K] (hd : 4 ≤ Fintype.card ι)
    (hn : ∀ i, 2 ≤ n i) :
    ∃ S : Set (Arr n K), Candidate S ∧ HighRank S ∧ 9 ≤ finrank K (diffSpan K S) := by
  have he := Two.square_identity K
  have hs := Two.square_lower K
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card ι by simpa using hd)
  have ij : f 0 ≠ f 1 := f.injective.ne (by decide)
  have ik : f 0 ≠ f 2 := f.injective.ne (by decide)
  have il : f 0 ≠ f 3 := f.injective.ne (by decide)
  have jk : f 1 ≠ f 2 := f.injective.ne (by decide)
  have jl : f 1 ≠ f 3 := f.injective.ne (by decide)
  have kl : f 2 ≠ f 3 := f.injective.ne (by decide)
  exact ⟨Binary.family (f 0) (f 1) (f 2) (f 3) n K,
    ⟨Binary.irred _ _ _ _, Binary.cond _ _ _ _ hn,
      Binary.no_center _ _ _ _ hn ij ik il jk jl kl he⟩,
    ⟨_,Binary.detects _ _ _ _ hn ij ik il jk jl kl he⟩,
    Binary.lower _ _ _ _ hn ij ik il jk jl kl hs⟩

end IrreducibleTensorCenters
