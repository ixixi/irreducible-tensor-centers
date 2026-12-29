module

public import IrreducibleTensorCenters.Basic

/-! # Polynomial tests over an infinite field -/

@[expose] public section
namespace IrreducibleTensorCenters

variable {A B σ τ K : Type} [Field K] {coord : A → σ → K} {coord' : B → τ → K}

theorem PolyFn.to_mv {f : A → K} (h : PolyFn coord f) :
    ∃ p : MvPolynomial σ K, ∀ x, MvPolynomial.eval (coord x) p = f x := by
  induction h with
  | var i => exact ⟨MvPolynomial.X i, fun _ => MvPolynomial.eval_X _⟩
  | const c => exact ⟨MvPolynomial.C c, fun _ => MvPolynomial.eval_C _⟩
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q, fun x => by rw [map_add, hp, hq]⟩
  | mul _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p*q, fun x => by rw [map_mul, hp, hq]⟩

theorem Irred.univ (K σ : Type) [Field K] [Infinite K] :
    Irred id (Set.univ : Set (σ → K)) := by
  refine ⟨Set.univ_nonempty, ?_⟩
  rintro f g hf hg ⟨x,_,hx⟩ ⟨y,_,hy⟩
  obtain ⟨p,hp⟩ := hf.to_mv
  obtain ⟨q,hq⟩ := hg.to_mv
  simp only [id_eq] at hp hq
  by_contra h
  have he : p * q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero, hp, hq]
    by_cases hfz : f z = 0
    · rw [hfz,zero_mul]
    · have hgz : g z = 0 := by
        by_contra ne
        exact h ⟨z,Set.mem_univ _,hfz,ne⟩
      rw [hgz,mul_zero]
  rcases mul_eq_zero.mp he with e | e
  · exact hx (by rw [← hp,e,map_zero])
  · exact hy (by rw [← hq,e,map_zero])

def pairCoord (coord : A → σ → K) (coord' : B → τ → K) (x : A × B) : σ ⊕ τ → K :=
  Sum.elim (coord x.1) (coord' x.2)

theorem PolyFn.fixLeft {f : A × B → K} (h : PolyFn (pairCoord coord coord') f) (a : A) :
    PolyFn coord' (fun b => f (a,b)) := by
  apply h.comp (F := fun b => (a,b))
  rintro (i|j)
  · exact .const (coord a i)
  · exact .var j

theorem PolyFn.fixRight {f : A × B → K} (h : PolyFn (pairCoord coord coord') f) (b : B) :
    PolyFn coord (fun a => f (a,b)) := by
  apply h.comp (F := fun a => (a,b))
  rintro (i|j)
  · exact .var i
  · exact .const (coord' b j)

/-- Polynomial irreducibility of a product by two successive choices.
The topology on the product is not the topological product. -/
theorem Irred.prod {S : Set A} {T : Set B} (h : Irred coord S) (k : Irred coord' T) :
    Irred (pairCoord coord coord') (S ×ˢ T) := by
  refine ⟨h.nonempty.prod k.nonempty, ?_⟩
  rintro f g hf hg ⟨⟨a,b⟩,⟨ha,hb⟩,h₁⟩ ⟨⟨c,d⟩,⟨hc,hd⟩,h₂⟩
  obtain ⟨x,hx,hf',hg'⟩ := h.meet (hf.fixRight b) (hg.fixRight d) ⟨a,ha,h₁⟩ ⟨c,hc,h₂⟩
  obtain ⟨y,hy,hf'',hg''⟩ := k.meet (hf.fixLeft x) (hg.fixLeft x) ⟨b,hb,hf'⟩ ⟨d,hd,hg'⟩
  exact ⟨(x,y), ⟨hx,hy⟩, hf'', hg''⟩

variable {S : Set (σ → K)}

def differences (S : Set (σ → K)) : Set (σ → K) :=
  {z | ∃ x ∈ S, ∃ y ∈ S, x - y = z}

theorem Irred.differences_image (h : Irred id S) : Irred id (differences S) := by
  let F := fun p : (σ → K) × (σ → K) => p.1 - p.2
  have eq : differences S = F '' (S ×ˢ S) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,e⟩
      exact ⟨(x,y),⟨hx,hy⟩,e⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,e⟩
      exact ⟨x,hx,y,hy,e⟩
  rw [eq]
  exact (h.prod h).image (F := F) (coord' := id)
    (fun i => (PolyFn.var (Sum.inl i)).sub (PolyFn.var (Sum.inr i)))

theorem Irred.translate (h : Irred id S) (D : σ → K) :
    Irred id ((fun x => x - D) '' S) :=
  h.image (F := fun x => x-D) (coord' := id) (fun i => (PolyFn.var i).sub (.const (D i)))

theorem Irred.open_ne {T : Set A} (h : Irred coord T) {p : A → K}
    (hp : PolyFn coord p) (h₀ : ∃ x ∈ T, p x ≠ 0) :
    Irred coord {x | x ∈ T ∧ p x ≠ 0} := by
  refine ⟨h₀, ?_⟩
  rintro f g hf hg ⟨x,⟨hx,px⟩,fx⟩ ⟨y,⟨hy,_⟩,gy⟩
  obtain ⟨z,hz,hz',gz⟩ := h.meet (hp.mul hf) hg ⟨x,hx,mul_ne_zero px fx⟩ ⟨y,hy,gy⟩
  obtain ⟨pz,fz⟩ := mul_ne_zero_iff.mp hz'
  exact ⟨z,⟨hz,pz⟩,fz,gz⟩

end IrreducibleTensorCenters
