module

public import IrreducibleTensorCenters.MatrixPlanes
public import IrreducibleTensorCenters.Support

/-! # Polynomial closure and transfer of the difference condition -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule Matrix

variable {σ K m p : Type} [Field K] {S : Set (σ → K)}

/-- The affine Zariski closure on the set of rational points. -/
def zClosure (S : Set (σ → K)) : Set (σ → K) :=
  {x | ∀ f, PolyFn id f → (∀ y ∈ S, f y = 0) → f x = 0}

theorem subset_zClosure (S : Set (σ → K)) : S ⊆ zClosure S :=
  fun _ hx _ _ h => h _ hx

theorem nonzero_on_closure {f : (σ → K) → K} (hf : PolyFn id f) :
    (∃ x ∈ zClosure S, f x ≠ 0) ↔ ∃ x ∈ S, f x ≠ 0 := by
  constructor
  · rintro ⟨x,hx,ne⟩
    by_contra! h
    exact ne (hx _ hf h)
  · rintro ⟨x,hx,ne⟩
    exact ⟨x,subset_zClosure S hx,ne⟩

theorem closure_irred : Irred id (zClosure S) ↔ Irred id S := by
  have t : PolyFn (id : (σ → K) → σ → K) (fun _ => (1 : K)) := .const _
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.nonempty
    obtain ⟨a,ha,_⟩ := (nonzero_on_closure (S := S) t).mp ⟨z,hz,one_ne_zero⟩
    refine ⟨⟨a,ha⟩,?_⟩
    intro f g hf hg ef eg
    obtain ⟨x,hx,fx,gx⟩ := h.meet hf hg ((nonzero_on_closure hf).mpr ef)
      ((nonzero_on_closure hg).mpr eg)
    obtain ⟨y,hy,ny⟩ := (nonzero_on_closure (S := S) (hf.mul hg)).mp ⟨x,hx,mul_ne_zero fx gx⟩
    exact ⟨y,hy,mul_ne_zero_iff.mp ny⟩
  · intro h
    refine ⟨h.nonempty.mono (subset_zClosure S),?_⟩
    intro f g hf hg ef eg
    obtain ⟨x,hx,e⟩ := h.meet hf hg ((nonzero_on_closure hf).mp ef)
      ((nonzero_on_closure hg).mp eg)
    exact ⟨x,subset_zClosure S hx,e⟩

theorem rank_on_closure [Fintype m] [Fintype p] {M : (σ → K) → Matrix m p K}
    (hp : PolyMat id M) {k : ℕ} (h : ∀ y ∈ S, (M y).rank ≤ k) :
    ∀ x ∈ zClosure S, (M x).rank ≤ k := by
  simp only [rank_le_iff_minors] at *
  intro x hx a b
  exact hx _ (hp.minor a b) (fun y hy => h y hy _ _)

theorem closure_span [Fintype σ] (S : Set (σ → K)) (hn : S.Nonempty) :
    diffSpan K (zClosure S) = diffSpan K S := by
  obtain ⟨a,ha⟩ := hn
  have ha' := subset_zClosure S ha
  apply le_antisymm
  · rw [diffSpan_eq_span_sub K ha']
    apply span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨D,hD⟩ := realize_mCols (diffSpan K S)
    let M (x : σ → K) : Matrix σ Unit K := Matrix.of fun i _ => x i - a i
    have hp : PolyMat id M := fun i _ => (PolyFn.var i).sub (.const _)
    have hm : ∀ z ∈ S, (D.fromCols (M z)).rank ≤ D.rank := by
      intro z hz
      rw [rank_fromCols_le_iff,hD,mCols_le]
      exact fun _ => sub_mem_diffSpan K hz ha
    have he := rank_on_closure (hp.fromCols_const D) hm y hy
    rw [rank_fromCols_le_iff,hD,mCols_le] at he
    exact he ()
  · apply span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact sub_mem_diffSpan K (subset_zClosure S hx) (subset_zClosure S hy)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {T : Set (Arr n K)}

omit [Fintype ι] in
theorem poly_cut_sub (I : Finset ι) (D : Arr n K) :
    PolyMat id (fun x : Arr n K => flat I (x-D)) :=
  fun a b => (PolyFn.var (splice I a b)).sub (.const _)

theorem closure_center {D : Arr n K} : IsCenter (zClosure T) D ↔ IsCenter T D := by
  refine ⟨fun h x hx => h x (subset_zClosure T hx),?_⟩
  intro h x hx I
  exact rank_on_closure (poly_cut_sub I D) (fun y hy => h _ hy I) x hx

theorem closure_B : ConditionB (zClosure T) ↔ ConditionB T := by
  refine ⟨fun h x hx y hy => h x (subset_zClosure T hx) y (subset_zClosure T hy),?_⟩
  intro h x hx y hy I
  have hp : PolyMat id (fun z : Arr n K => flat I (x-z)) :=
    fun a b => (PolyFn.const _).sub (.var (splice I a b))
  exact rank_on_closure hp (fun z hz =>
    rank_on_closure (poly_cut_sub I z) (fun w hw => h _ hw _ hz I) x hx) y hy


/-- Over a finite field even one coordinate can be isolated by a polynomial. -/
theorem Irred.finite_subsingleton [Finite K] (hi : Irred id S) : S.Subsingleton := by
  classical
  let _ := Fintype.ofFinite K
  intro x hx y hy
  funext i
  by_contra h
  let q (w : σ → K) := ∏ c ∈ Finset.univ.erase (x i), (w i - c)
  have hp : PolyFn id q :=
    PolyFn.prod (f := fun c (w : σ → K) => w i - c) _ (fun c _ => (PolyFn.var i).sub (.const c))
  have hz : q x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc => sub_ne_zero.mpr (Finset.mem_erase.mp hc).1.symm
  have hg : PolyFn id (fun w : σ → K => w i - x i) := (PolyFn.var i).sub (.const _)
  obtain ⟨z,_,hne,hd⟩ := hi.meet hp hg ⟨x,hx,hz⟩ ⟨y,hy,sub_ne_zero.mpr (Ne.symm h)⟩
  exact hne (Finset.prod_eq_zero (Finset.mem_erase.mpr
    ⟨sub_ne_zero.mp hd,Finset.mem_univ (z i)⟩) (sub_self _))

end IrreducibleTensorCenters
