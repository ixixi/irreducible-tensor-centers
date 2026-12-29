module

public import IrreducibleTensorCenters.CenterPolar
public import IrreducibleTensorCenters.AffineBinary

/-! # Sharpness of three active axes for uniqueness -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters
namespace TwoLegs
open Module Submodule Matrix Finset
variable {K : Type} [Field K]

abbrev dims : Bool → ℕ := fun _ => 2

def point (t : K) (a : Word dims) : K :=
  if a false = 0 then (if a true = 0 then 1 else t) else
    if a true = 0 then t⁻¹ else 1

def shift (r : K) (a : Word dims) : K :=
  if a false = 0 then (if a true = 0 then 1-r else 0) else
    if a true = 0 then 0 else 1-r⁻¹

def family (K : Type) [Field K] : Set (Arr dims K) := point '' {t : K | t ≠ 0}

theorem irred (K : Type) [Field K] [Infinite K] : Irred id (family K) := by
  let c (t : K) (_ : Unit) := t
  have h : Irred c Set.univ := by
    have e : (Set.univ : Set K) = (fun f : Unit → K => f ()) '' Set.univ := by
      ext t
      exact ⟨fun _ => ⟨fun _ => t,Set.mem_univ _,rfl⟩,fun _ => Set.mem_univ _⟩
    rw [e]
    exact (Irred.univ K Unit).image (F := fun f => f ()) (fun _ => .var ())
  have hp : PolyFn c id := .var ()
  have ho := h.open_ne hp ⟨1,Set.mem_univ _,one_ne_zero⟩
  simp only [Set.mem_univ,true_and,id_eq] at ho
  apply ho.rational (F := point)
  intro a
  by_cases h : a false = 0 <;> by_cases k : a true = 0
  · exact ⟨_,_,hp,hp,fun t ht => ⟨ht,by simp [point,h,k]⟩⟩
  · exact ⟨_,_,hp.mul hp,hp,fun t ht => ⟨ht,by simp [point,h,k]⟩⟩
  · exact ⟨_,_,.const 1,hp,fun t ht => ⟨ht,by simpa [point,h,k] using (inv_mul_cancel₀ ht).symm⟩⟩
  · exact ⟨_,_,hp,hp,fun t ht => ⟨ht,by simp [point,h,k]⟩⟩

theorem isCenter {r : K} (hr : r ≠ 0) : IsCenter (family K) (shift r) := by
  rintro _ ⟨t,ht,rfl⟩
  change t ≠ 0 at ht
  let u (i : Fin 2) : K := if i = 0 then 1 else (t*r)⁻¹
  let v (i : Fin 2) : K := if i = 0 then r else t
  have e : (point t - shift r : Arr dims K) = fun a => u (a false) * v (a true) := by
    funext a
    simp only [Pi.sub_apply,point,shift,u,v]
    split_ifs <;> field_simp <;> ring
  rw [e]
  intro I
  apply rank_one_iff_exchange.mpr
  intro a b
  by_cases l : false ∈ I <;> by_cases k : true ∈ I <;>
    simp only [splice,l,k,ite_true,ite_false] <;> ring

theorem two_active [Infinite K] : (active (family K)).card = 2 := by
  classical
  obtain ⟨t,h⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have ⟨ht,hn⟩ : t ≠ 0 ∧ t ≠ 1 := by simpa using h
  have a : point t - point 1 ∈ diffSpan K (family K) :=
    sub_mem_diffSpan K ⟨t,ht,rfl⟩ ⟨1,one_ne_zero,rfl⟩
  have b : ∀ i : Bool, 2 ≤ legDim (family K) i := by
    intro i
    have H : mCols (flat {i} (point t - point 1)) ≤ cutSupport (family K) {i} :=
      mCols_le.mpr (slice_support a {i})
    apply le_trans _ (finrank_mono H)
    rw [finrank_mCols]
    by_contra! he
    let u : Word dims := fun i => if i then 1 else 0
    let v : Word dims := fun i => if i then 0 else 1
    have ht' : t⁻¹ ≠ 1 := by simpa
    have e := rank_one_iff_exchange.mp (show (flat {i} (point t - point 1)).rank ≤ 1 by omega) u v
    cases i <;> simp [point,splice,u,v,ht',hn,sub_eq_zero] at e
  have e : active (family K) = univ := by
    ext i
    simp [active,b]
  rw [e]
  decide

theorem two_axis_counterexample (K : Type) [Field K] [Infinite K] :
    ∃ S : Set (Arr dims K), Irred id S ∧ (active S).card = 2 ∧
      ∃ D E, IsCenter S D ∧ IsCenter S E ∧ D ≠ E := by
  classical
  obtain ⟨t,h⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have ⟨ht,hn⟩ : t ≠ 0 ∧ t ≠ 1 := by simpa using h
  refine ⟨family K, irred K, two_active,shift t,shift 1,isCenter ht,isCenter one_ne_zero,?_⟩
  intro he
  have := congrFun he (fun _ => 0)
  simp [shift,sub_eq_zero,hn.symm] at this

end TwoLegs
end IrreducibleTensorCenters
