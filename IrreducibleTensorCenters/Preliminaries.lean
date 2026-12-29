module

public import IrreducibleTensorCenters.Fixed
public import IrreducibleTensorCenters.Exchange
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-! # Affine, topological, and rank preliminaries -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix Finset
variable {K σ : Type} [Field K] {S : Set (σ → K)}

theorem affine_directions {V : Type} [AddCommGroup V] [Module K V] (T : Set V) :
    (affineSpan K T).direction = diffSpan K T := by
  rw [direction_affineSpan]
  rfl

theorem Irred.finite_points (hi : Irred id S) (hs : S.Finite) : S.Subsingleton := by
  classical
  intro x hx y hy
  funext i
  by_contra h
  let B := (hs.image (fun z => z i)).toFinset.erase (x i)
  let q (w : σ → K) := ∏ c ∈ B, (w i - c)
  have hp : PolyFn id q :=
    PolyFn.prod (f := fun c (w : σ → K) => w i - c) _ (fun c _ => (PolyFn.var i).sub (.const c))
  have hz : q x ≠ 0 :=
    prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (mem_erase.mp hc).1.symm
  have hg : PolyFn id (fun w : σ → K => w i - x i) := (PolyFn.var i).sub (.const _)
  obtain ⟨z,hm,hne,hd⟩ := hi.meet hp hg ⟨x,hx,hz⟩ ⟨y,hy,sub_ne_zero.mpr (Ne.symm h)⟩
  exact hne (prod_eq_zero (show z i ∈ B from mem_erase.mpr
    ⟨sub_ne_zero.mp hd,by rw [Set.Finite.mem_toFinset];exact ⟨z,hm,rfl⟩⟩) (sub_self _))

def RelativeOpen (S T : Set (σ → K)) : Prop :=
  T ⊆ S ∧ ∀ x ∈ T, ∃ f, PolyFn id f ∧ f x ≠ 0 ∧ ∀ y ∈ S, f y ≠ 0 → y ∈ T

theorem Irred.relativeOpen {T : Set (σ → K)} (h : Irred id S)
    (ho : RelativeOpen S T) (hn : T.Nonempty) : Irred id T := by
  refine ⟨hn,?_⟩
  rintro f g hf hg ⟨x,hx,fx⟩ ⟨y,hy,gy⟩
  obtain ⟨p,hp,px,inc⟩ := ho.2 x hx
  obtain ⟨z,hz,fp,gz⟩ := h.meet (hf.mul hp) hg
    ⟨x,ho.1 hx,mul_ne_zero fx px⟩ ⟨y,ho.1 hy,gy⟩
  obtain ⟨fz,pz⟩ := mul_ne_zero_iff.mp fp
  exact ⟨z,inc _ hz pz,fz,gz⟩

theorem irred_iff_opens : Irred id S ↔ S.Nonempty ∧
    ∀ U V, RelativeOpen S U → RelativeOpen S V → U.Nonempty → V.Nonempty → (U ∩ V).Nonempty := by
  constructor
  · intro h
    refine ⟨h.nonempty,?_⟩
    rintro U V hu hv ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨p,hp,px,u⟩ := hu.2 _ hx
    obtain ⟨q,hq,qy,v⟩ := hv.2 _ hy
    obtain ⟨z,hz,pz,qz⟩ := h.meet hp hq ⟨x,hu.1 hx,px⟩ ⟨y,hv.1 hy,qy⟩
    exact ⟨z,u z hz pz,v z hz qz⟩
  · rintro ⟨hn,h⟩
    have op {f : (σ → K) → K} (hf : PolyFn id f) :
        RelativeOpen S {x | x ∈ S ∧ f x ≠ 0} :=
      ⟨fun _ hx => hx.1,fun _ hx => ⟨f,hf,hx.2,fun _ hy ne => ⟨hy,ne⟩⟩⟩
    refine ⟨hn,?_⟩
    intro f g hf hg ef eg
    obtain ⟨z,⟨hz,fz⟩,_,gz⟩ := h _ _ (op hf) (op hg) ef eg
    exact ⟨z,hz,fz,gz⟩

theorem closure_span_all [Fintype σ] (S : Set (σ → K)) :
    diffSpan K (zClosure S) = diffSpan K S := by
  rcases S.eq_empty_or_nonempty with h|hn
  · have e : zClosure S = S := by
      rw [h]
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact one_ne_zero (hx _ (.const 1) (by simp))
    rw [e]
  · exact closure_span S hn

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {T : Set (Arr n K)}

theorem trivial_cuts (x : Arr n K) :
    (flat ∅ x).rank ≤ 1 ∧ (flat univ x).rank ≤ 1 := by
  have e (a b : Word n) : splice ∅ a b = b := by funext j;simp [splice]
  have h : (flat ∅ x).rank ≤ 1 := rank_one_iff_exchange.mpr fun a b => by rw [e,e,mul_comm]
  exact ⟨h,by simpa [flat_compl] using
    (show (flat (∅ : Finset ι)ᶜ x).rank ≤ 1 from by rw [flat_compl,rank_transpose];exact h)⟩

theorem IsCenter.condition {D : Arr n K} (h : IsCenter T D) : ConditionB T := by
  intro x hx y hy I
  have u := h _ hx I
  have v := h _ hy I
  have t := finrank_sup_add_finrank_inf_eq (mCols (flat I (x-D))) (mCols (flat I (y-D)))
  have a := finrank_mono (mCols_sub_le (flat I (x-D)) (flat I (y-D)))
  rw [finrank_mCols,finrank_mCols] at t
  rw [finrank_mCols,← flat_sub,sub_sub_sub_cancel_right] at a
  omega

theorem condition_translate (T : Set (Arr n K)) (D : Arr n K) :
    ConditionB ((fun x => x-D) '' T) ↔ ConditionB T := by
  constructor
  · intro h x hx y hy I
    simpa only [sub_sub_sub_cancel_right] using h (x-D) ⟨x,hx,rfl⟩ (y-D) ⟨y,hy,rfl⟩ I
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ I
    rw [sub_sub_sub_cancel_right]
    exact h _ hx _ hy _

theorem center_at_base {x₀ : Arr n K} (h : diffSpan K T = ⊥) (hx : x₀ ∈ T) :
    IsCenter T x₀ := by
  intro x ha I
  have eq := sub_mem_diffSpan K ha hx
  rw [h,Submodule.mem_bot] at eq
  rw [eq,show flat I (0 : Arr n K) = 0 from rfl,Matrix.rank_zero]
  exact Nat.zero_le _

end IrreducibleTensorCenters
