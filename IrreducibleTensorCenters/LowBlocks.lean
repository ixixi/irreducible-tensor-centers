module

public import IrreducibleTensorCenters.Tangent
public import IrreducibleTensorCenters.LowSpace
public import IrreducibleTensorCenters.AffineProduct
public import IrreducibleTensorCenters.Support

/-! # Full rectangular and binary blocks -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
open Finset Function Module Submodule Matrix
variable {ι K : Type} {n : ι → ℕ} [Fintype ι] [DecidableEq ι] [Field K]

namespace LowBlock
abbrev BoxSet (n : ι → ℕ) := ∀ i, Finset (Fin (n i))
variable {B : BoxSet n}

def full (K : Type) [Field K] (B : BoxSet n) : Submodule K (Arr n K) where
  carrier := {w | ∀ x, (¬ ∀ i, x i ∈ B i) → w x = 0}
  add_mem' := fun a b x h => by simp [a x h,b x h]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun t _ a x h => by simp [a x h]

theorem dim (K : Type) [Field K] (B : BoxSet n) :
    finrank K (full K B) = ∏ i, (B i).card := by
  let f : full K B →ₗ[K] ((∀ i, ↥(B i)) → K) :=
    { toFun := fun w x => w.val (fun i => (x i).val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    funext x
    by_cases h : ∀ i, x i ∈ B i
    · exact congrFun hw (fun i => ⟨x i,h i⟩)
    · exact w.property x h
  have hs : Surjective f := by
    intro g
    let w (x : Word n) := if h : ∀ i, x i ∈ B i then g (fun i => ⟨x i,h i⟩) else 0
    refine ⟨⟨w,fun x hx => dite_eq_right hx⟩,?_⟩
    funext x
    change w (fun i => (x i).val) = g x
    rw [show w _ = _ from dite_eq_left (fun i => (x i).property)]
  rw [(LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq,finrank_pi,Fintype.card_pi]
  simp

variable [∀ i, NeZero (n i)] {i j k : ι}

theorem block_rank (h0 : ∀ r, 0 ∈ B r) (h : ∀ r, r ≠ i → r ≠ j → r ≠ k → B r = {0})
    (v : Fin (n i)) (u : Fin (n j)) (t : Fin (n k))
    (hj : B j = {0,u}) (hk : B k = {0,t} ∨ B k = {0})
    (hi : B i = {0,v} ∨ B k = {0}) : LowRank (full K B) := by
  intro w hw
  have binary (I : Finset ι) (l : ι) (p : Fin (n l)) (hl : B l ⊆ {0,p})
      (rest : ∀ a ∉ I, a ≠ l → B a = {0}) : (flat I w).rank ≤ 2 := by
    refine Box.binary_columns (fun a b => b ∈ B a) h0 I l p (fun b hb => by simpa using hl hb)
      (fun a ha he b hb => ?_) w hw
    simpa [rest a ha he] using hb
  have main (I : Finset ι) (ii : i ∈ I) : (flat I w).rank ≤ 2 := by
    by_cases jI : j ∈ I
    · refine binary I k t (by rcases hk with e|e <;> simp [e]) ?_
      exact fun a ha e => h a (fun r => ha (r.symm ▸ ii)) (fun r => ha (r.symm ▸ jI)) e
    by_cases ki : k ∈ I ∨ B k = {0}
    · refine binary I j u (by rw [hj]) ?_
      intro a ha e
      by_cases ak : a = k
      · subst a; exact ki.resolve_left ha
      exact h a (fun r => ha (r.symm ▸ ii)) e ak
    push Not at ki
    rw [← rank_transpose,← flat_compl]
    refine binary Iᶜ i v (by rw [hi.resolve_right ki.2]) ?_
    intro a ha e
    have ai := not_not.mp (mt mem_compl.mpr ha)
    exact h a e (fun r => jI (r ▸ ai)) (fun r => ki.1 (r ▸ ai))
  intro I
  by_cases ii : i ∈ I
  · exact main I ii
  rw [← rank_transpose,← flat_compl]
  exact main Iᶜ (mem_compl.mpr ii)

/-- Every full block containing a two-by-two square has no center. -/
theorem no_center (h0 : ∀ r, 0 ∈ B r) (ij : i ≠ j)
    {v : Fin (n i)} {u : Fin (n j)} (hv : v ∈ B i) (hu : u ∈ B j)
    (vn : v ≠ 0) (un : u ≠ 0) : ¬ ∃ D, IsCenter (↑(full K B) : Set (Arr n K)) D := by
  classical
  rintro ⟨D,hD⟩
  let a : Word n := Pi.single i v
  let b : Word n := Pi.single j u
  let w (x : Word n) := if ∀ r, x r ∈ B r then
      D x + (if (x i = 0 ↔ x j = 0) then 1 else 0) else 0
  have hw : w ∈ full K B := fun x hx => ite_eq_right hx
  have valid (x : Word n) (hx : x i ∈ B i) (hy : x j ∈ B j)
      (h : ∀ r, r ≠ i → r ≠ j → x r = 0) : ∀ r, x r ∈ B r := by
    intro r
    by_cases ri : r = i
    · subst r; exact hx
    by_cases rj : r = j
    · subst r; exact hy
    rw [h r ri rj]; exact h0 _
  have z : ∀ r, (0 : Word n) r ∈ B r := h0
  have p : ∀ r, a r ∈ B r := valid a (by simpa [a]) (by simp [a,ij.symm,h0])
    (fun r ri _ => by simp [a,ri])
  have q : ∀ r, b r ∈ B r := valid b (by simp [b,ij,h0]) (by simpa [b])
    (fun r _ rj => by simp [b,rj])
  have l (x y : Word n) (hx : ∀ r, x r ∈ B r) (hy : ∀ r, y r ∈ B r) :
      flat {i} (w - D) x y = if (x i = 0 ↔ y j = 0) then 1 else 0 := by
    have hx' : ∀ r, splice {i} x y r ∈ B r := by
      intro r; unfold splice; split; exact hx r; exact hy r
    rw [flat_apply, Pi.sub_apply, show w _ = _ from ite_eq_left hx']
    simp [splice,ij.symm]
  have ht := (rank_le_iff_minors _ 1).mp (hD _ hw {i}) ![0,a] ![0,b]
  rw [det_fin_two] at ht
  change flat {i} (w - D) 0 0 * flat {i} (w - D) a b -
    flat {i} (w - D) 0 b * flat {i} (w - D) a 0 = 0 at ht
  rw [l _ _ z z,l _ _ p q,l _ _ z q,l _ _ p z] at ht
  simp [a,b,vn,un] at ht

theorem outside (h0 : ∀ r, 0 ∈ B r) (ij : i ≠ j)
    {v : Fin (n i)} {u : Fin (n j)} (hv : v ∈ B i) (hu : u ∈ B j)
    (vn : v ≠ 0) (un : u ≠ 0) : ¬ ∃ U, IsTangent U ∧ full K B ≤ U := by
  rintro ⟨U,⟨c,r,hr,rfl⟩,le⟩
  have next (s : ι) {p : Fin (n s)} (hp : p ∈ B s) (ne : p ≠ 0) :
      ∃ q ∈ B s, q ≠ c s := by
    by_cases h : c s = 0
    · exact ⟨p,hp,h.symm ▸ ne⟩
    exact ⟨0,h0 _,Ne.symm h⟩
  obtain ⟨x,hx,ex⟩ := next i hv vn
  obtain ⟨y,hy,ey⟩ := next j hu un
  let a : Word n := update (Pi.single i x) j y
  have ok : ∀ s, a s ∈ B s := by
    intro s
    by_cases sj : s = j
    · subst s; simpa [a]
    by_cases si : s = i
    · subst s; simpa [a,ij]
    simp [a,sj,si,h0]
  have hm : Pi.single a (1 : K) ∈ full K B :=
    fun z hz => Pi.single_eq_of_ne (show z ≠ a from fun e => hz (e.symm ▸ ok)) _
  have ai : a i ≠ c i := by simpa [a,ij] using ex
  have aj : a j ≠ c j := by simpa [a] using ey
  have p : Tangent.part c {i} a ≠ a :=
    fun e => aj (by simpa [ij.symm] using congrFun e.symm j)
  have q : Tangent.part c {i}ᶜ a ≠ a :=
    fun e => ai (by simpa using congrFun e.symm i)
  have ac : c ≠ a := fun e => ai (congrFun e.symm i)
  have ht := Tangent.split hr (le hm) {i} a
  simp [p,q,ac] at ht

end LowBlock
end IrreducibleTensorCenters
