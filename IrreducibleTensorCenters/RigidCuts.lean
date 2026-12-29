module

public import IrreducibleTensorCenters.Rigid
public import IrreducibleTensorCenters.RigidRank

/-! # Testing cuts on the sampled four-factor block -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Matrix Module Submodule Two Finset
open scoped Kronecker

variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {n : ι → ℕ} {S : Set (Arr n K)} {I J : Finset ι}
variable {x : Arr n K}

theorem sample_joint {A B J : Finset ι} {r s : Fin 2 → Word n}
    (hr : Samples (cutSupport S A) r) (hs : Samples (cutSupport S B) s)
    (ha : A ⊆ I) (hb : B ⊆ Iᶜ) (hj : J = A ∪ B) :
    Samples (cutSupport S J) (fun t : Ix => splice I (r t.1) (s t.2)) := by
  subst J
  intro u hu hz
  have h (i : Fin 2) : slice B (r i) u = 0 := by
    apply hs _ (slice_mem_cutSupport subset_union_right hu (r i))
    intro j
    rw [slice_apply,← cutSupport_const hu _ (r i)]
    have he : u (splice I (r i) (s j)) = 0 := hz (i,j)
    rw [← cutSupport_const hu (splice I (r i) (s j)) (r i)] at he
    convert he using 2
    funext k
    by_cases x : k ∈ A
    · simp [splice,x,ha x,show k ∉ B from fun t => mem_compl.mp (hb t) (ha x)]
    · by_cases y : k ∈ B
      · simp [splice,x,y,mem_compl.mp (hb y)]
      · simp [splice,x,y]
  funext a
  have h2 : slice A a u = 0 := by
    apply hr _ (slice_mem_cutSupport subset_union_left hu a)
    intro i
    have he := congrFun (h i) a
    simp only [slice_apply,Pi.zero_apply] at he ⊢
    rw [← cutSupport_const hu _ a]
    rw [← cutSupport_const hu _ a] at he
    convert he using 2
    funext j
    by_cases x : j ∈ A
    · simp [splice,x,show j ∉ B from fun t => mem_compl.mp (hb t) (ha x)]
    · by_cases y : j ∈ B <;> simp [splice,x,y]
  simpa using congrFun h2 a


namespace Grid

variable (g : Grid S I) (h : Grid S Iᶜ)

theorem cross_rank (hx : x ∈ diffSpan K S) :
    (flat {g.i,h.i} x).rank = (g.cross h x).rank := by
  have ig := (mem_inter.mp g.hi).1
  have ih := (mem_inter.mp h.hi).1
  have hni := mem_compl.mp ih
  rw [g.cross_submatrix h]
  have sm := sample_joint (S := S) g.row h.row (singleton_subset_iff.mpr ig)
    (singleton_subset_iff.mpr ih) (show ({g.i,h.i} : Finset ι) = {g.i} ∪ {h.i} by simp)
  have st := sample_joint g.col h.col (erase_subset _ _) (erase_subset _ _)
    (show ({g.i,h.i} : Finset ι)ᶜ = I.erase g.i ∪ Iᶜ.erase h.i by
      ext k
      simp only [mem_compl,mem_insert,mem_singleton,mem_union,mem_erase]
      grind)
  symm
  apply rank_sample sm st (mCols_le.mpr (fun _ => slice_support hx _ _))
  rw [← flat_compl]
  exact mCols_le.mpr (fun _ => slice_support hx _ _)

/-- Exchange the two subblocks of the second side. -/
def other : Arr n K →ₗ[K] Matrix Ix Ix K where
  toFun t := Matrix.of fun a b =>
    t (splice I (g.pick (a.1,b.1)) (h.pick (b.2,a.2)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem other_rank (hx : x ∈ diffSpan K S) :
    (flat ({g.i} ∪ Iᶜ.erase h.i) x).rank = (g.other h x).rank := by
  have ig := (mem_inter.mp g.hi).1
  have ih := (mem_inter.mp h.hi).1
  have hni := mem_compl.mp ih
  let J := ({g.i} ∪ Iᶜ.erase h.i)
  have sm := sample_joint g.row h.col (singleton_subset_iff.mpr ig)
    (erase_subset _ _) (show J = _ from rfl)
  have st := sample_joint g.col h.row (erase_subset _ _) (singleton_subset_iff.mpr ih)
    (show Jᶜ = I.erase g.i ∪ {h.i} by
      ext k
      simp only [J,mem_compl,mem_singleton,mem_union,mem_erase]
      grind)
  have e : g.other h x = (flat J x).submatrix
      (fun a => splice I (g.r a.1) (h.s a.2)) (fun b => splice I (g.s b.1) (h.r b.2)) := by
    ext a b
    change x (splice I (g.pick (a.1,b.1)) (h.pick (b.2,a.2))) = x _
    congr 1
    funext k
    by_cases hk : k ∈ I
    · simp [splice,J,pick,hk]
    · simp [splice,J,pick,hk,show k ≠ g.i from fun u => hk (u.symm ▸ ig),ite_not]
  rw [e]
  symm
  apply rank_sample sm st (mCols_le.mpr (fun _ => slice_support hx _ _))
  rw [← flat_compl]
  exact mCols_le.mpr (fun _ => slice_support hx _ _)

theorem second_axis (d : DoubleSide S I) :
    ∃ j, j ≠ g.i ∧ I ∩ active S = {g.i,j} ∧ legDim S g.i = 2 ∧ legDim S j = 2 := by
  obtain ⟨i,j,ne,he,hi,hj⟩ := d
  have h := g.hi
  rw [he,mem_insert,mem_singleton] at h
  rcases h with h|h
  · rw [h];exact ⟨j,ne.symm,he,hi,hj⟩
  · rw [h];exact ⟨i,ne,by rw [pair_comm];exact he,hj,hi⟩


set_option maxHeartbeats 900000 in
theorem three_cuts (l : DoubleSide S I) (r : DoubleSide S Iᶜ)
    (hx : x ∈ diffSpan K S) (h0 : (flat I x).rank ≤ 2)
    (h1 : (g.cross h x).rank ≤ 2) (h2 : (g.other h x).rank ≤ 2) :
    ∀ J, (flat J x).rank ≤ 2 := by
  obtain ⟨j,nj,hj,dg,dj⟩ := g.second_axis l
  obtain ⟨k,nk,hk,dh,dk⟩ := h.second_axis r
  have hcov (i : ι) (hi : i ∈ active S) : (i = g.i ∨ i = j) ∨ i = h.i ∨ i = k := by
    by_cases him : i ∈ I
    · left
      simpa [hj] using (mem_inter.mpr ⟨him,hi⟩ : i ∈ I ∩ active S)
    · right
      simpa [hk] using (mem_inter.mpr ⟨mem_compl.mpr him,hi⟩ : i ∈ Iᶜ ∩ active S)
  have ig := (mem_inter.mp g.hi).1
  have ih := mem_compl.mp (mem_inter.mp h.hi).1
  have ij := (mem_inter.mp (show j ∈ I ∩ active S by rw [hj]; simp)).1
  have ik := mem_compl.mp (mem_inter.mp (show k ∈ Iᶜ ∩ active S by rw [hk]; simp)).1
  have jh : j ≠ h.i := fun e => ih (e ▸ ij)
  have kg : k ≠ g.i := fun e => ik (e.symm ▸ ig)
  have hg : h.i ≠ g.i := fun e => ih (e.symm ▸ ig)
  have test (J : Finset ι) (a : g.i ∈ J) : (flat J x).rank ≤ 2 := by
    by_cases b : j ∈ J
    · by_cases c : h.i ∈ J
      · rw [← rank_transpose,← flat_compl]
        exact rank_small_side (J := Jᶜ) hx k dk (by intro i hi;rcases hcov i hi with (e|e)|(e|e) <;> rw [e] <;> simp [a,b,c])
      by_cases d : k ∈ J
      · rw [← rank_transpose,← flat_compl]
        exact rank_small_side (J := Jᶜ) hx h.i dh
          (by intro i hi;rcases hcov i hi with (e|e)|(e|e) <;> rw [e] <;> simp [a,b,d])
      rw [rank_agree (A := J) (B := I) hx (by intro i hi; rcases hcov i hi with (e|e)|(e|e) <;> rw [e] <;> simp [a,b,c,d,ig,ij,ih,ik])]
      exact h0
    by_cases c : h.i ∈ J
    · by_cases d : k ∈ J
      · rw [← rank_transpose,← flat_compl]
        exact rank_small_side (J := Jᶜ) hx j dj (by intro i hi;rcases hcov i hi with (e|e)|(e|e) <;> rw [e] <;> simp [a,c,d])
      rw [rank_agree (A := J) (B := {g.i,h.i}) hx (by
        intro i hi;rcases hcov i hi with (e|e)|(e|e) <;> rw [e] <;> simp [a,b,c,d,nj,nk,jh,kg]),g.cross_rank h hx]
      exact h1
    by_cases d : k ∈ J
    · rw [rank_agree (A := J) (B := {g.i} ∪ Iᶜ.erase h.i) hx (by
        intro i hi;rcases hcov i hi with (e|e)|(e|e) <;> rw [e] <;> simp [a,b,c,d,ij,nj,nk,hg,ik]),g.other_rank h hx]
      exact h2
    exact rank_small_side (J := J) hx g.i dg
      (by intro i hi;rcases hcov i hi with (e|e)|(e|e) <;> rw [e] <;> simp [b,c,d])
  intro J
  by_cases a : g.i ∈ J
  · exact test J a
  · rw [← rank_transpose,← flat_compl];exact test _ (mem_compl.mpr a)

end Grid
end IrreducibleTensorCenters

