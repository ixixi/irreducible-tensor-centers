module

public import IrreducibleTensorCenters.Geometry
public import IrreducibleTensorCenters.Tensor
public import IrreducibleTensorCenters.MatrixUnique
public import IrreducibleTensorCenters.MatrixClosed

/-! # Cut centers and contraction spaces -/

@[expose] public section
noncomputable section
namespace IrreducibleTensorCenters

open Module Submodule

variable {ι K : Type} [DecidableEq ι] [Field K] {n : ι → ℕ} {S : Set (Arr n K)}
variable {I J : Finset ι}

def slice (I : Finset ι) (b : Word n) : Arr n K →ₗ[K] Arr n K where
  toFun x := (flat I x).col b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem slice_apply (I : Finset ι) (b : Word n) (x : Arr n K) (a : Word n) :
    slice I b x a = x (splice I a b) := rfl

theorem slice_slice (s : J ⊆ I) (b c : Word n) (x : Arr n K) :
    slice J c (slice I b x) = slice J (splice I c b) x := by
  funext a
  simp only [slice_apply]
  congr 1
  funext i
  by_cases hij : i ∈ J
  · simp [splice, hij, s hij]
  · simp [splice,hij]

theorem slice_support {z : Arr n K} (hz : z ∈ diffSpan K S) (I : Finset ι) (b : Word n) :
    slice I b z ∈ cutSupport S I := by
  unfold cutSupport matrixLeft
  rw [diffSpan_flat]
  exact subset_span ⟨flat I z,⟨z,hz,rfl⟩,b,rfl⟩

theorem cutSupport_le {U : Submodule K (Arr n K)} :
    cutSupport S I ≤ U ↔ ∀ z ∈ diffSpan K S, ∀ b, slice I b z ∈ U := by
  refine ⟨fun h _ hZ b => h (slice_support hZ I b), fun h => ?_⟩
  apply matrixLeft_le
  rw [diffSpan_flat]
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

theorem slice_mem_cutSupport (s : J ⊆ I) {v : Arr n K} (hv : v ∈ cutSupport S I)
    (c : Word n) : slice J c v ∈ cutSupport S J := by
  suffices cutSupport S I ≤ (cutSupport S J).comap (slice J c) from this hv
  rw [cutSupport_le]
  intro z hz b
  rw [mem_comap, slice_slice s]
  exact slice_support hz _ _

theorem cutSupport_const {v : Arr n K} (hv : v ∈ cutSupport S I) (a b : Word n) :
    v (splice I a b) = v a := by
  have eq : slice I b v = v := by
    suffices cutSupport S I ≤ LinearMap.ker (slice I b - LinearMap.id (R := K)) from
      sub_eq_zero.mp (LinearMap.mem_ker.mp (this hv))
    rw [cutSupport_le]
    intro z hz c
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,slice_slice (Finset.Subset.refl I)]
    funext a
    simp only [slice_apply]
    congr 1
    funext i
    by_cases hi : i ∈ I <;> simp [splice,hi]
  exact congrFun eq a

omit [DecidableEq ι] in
theorem diffSpan_translate (S : Set (Arr n K)) (D : Arr n K) :
    diffSpan K ((fun x => x - D) '' S) = diffSpan K S := by
  unfold diffSpan
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y,hy,(sub_sub_sub_cancel_right _ _ _).symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x-D,⟨x,hx,rfl⟩,y-D,⟨y,hy,rfl⟩,sub_sub_sub_cancel_right _ _ _⟩

theorem cutSupport_translate (S : Set (Arr n K)) (D : Arr n K) (I : Finset ι) :
    cutSupport ((fun x => x - D) '' S) I = cutSupport S I := by
  unfold cutSupport matrixLeft
  rw [diffSpan_flat,diffSpan_translate,diffSpan_flat]

variable [Fintype ι]

omit [Field K] in
theorem flat_compl (I : Finset ι) (x : Arr n K) : flat Iᶜ x = (flat I x).transpose := by
  ext a b
  simp only [Matrix.transpose_apply,flat_apply]
  congr 1
  funext i
  simp [splice,ite_not]

theorem cutSupport_compl (S : Set (Arr n K)) (I : Finset ι) :
    cutSupport S Iᶜ = matrixRight (flat I '' S) := by
  unfold cutSupport matrixLeft matrixRight
  rw [diffSpan_flat,diffSpan_flat]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,i,rfl⟩
    exact ⟨flat I z,⟨z,hz,rfl⟩,i,by change _ = (flat Iᶜ z).col i; rw [flat_compl]; rfl⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,i,rfl⟩
    exact ⟨flat Iᶜ z,⟨z,hz,rfl⟩,i,by rw [flat_compl];rfl⟩

theorem cutSupport_univ (S : Set (Arr n K)) :
    cutSupport S Finset.univ = diffSpan K S := by
  have e (b : Word n) (x : Arr n K) : slice Finset.univ b x = x := by
    funext a
    rw [slice_apply]; congr 1; funext i; simp [splice]
  apply le_antisymm
  · rw [cutSupport_le]
    exact fun z hz b => (e b z).symm ▸ hz
  · intro z hz
    by_cases h : Nonempty (Word n)
    · obtain ⟨b⟩ := h
      exact (e b z) ▸ slice_support hz Finset.univ b
    · have h0 : z = 0 := funext (fun b => False.elim (h ⟨b⟩))
      rw [h0]
      exact zero_mem _

def Detects (S : Set (Arr n K)) (I : Finset ι) : Prop :=
  ∃ z ∈ diffSpan K S, 3 ≤ (flat I z).rank

theorem Detects.image (h : Detects S I) :
    ∃ M ∈ diffSpan K (flat I '' S), 3 ≤ M.rank := by
  obtain ⟨z,hz,h⟩ := h
  rw [diffSpan_flat]
  exact ⟨flat I z,⟨z,hz,rfl⟩,h⟩

theorem Detects.compl (h : Detects S I) : Detects S Iᶜ := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hz,by rw [flat_compl,Matrix.rank_transpose];exact h⟩

theorem Detects.support (h : Detects S I) : 3 ≤ finrank K (cutSupport S I) := by
  obtain ⟨z,hz,h⟩ := h
  exact h.trans (rank_le_of_colBlock (X := flat I z) fun b => slice_support hz _ b)

theorem center_unique {D E : Arr n K} (h : HighRank S)
    (hd : IsCenter S D) (he : IsCenter S E) : D = E := by
  obtain ⟨I,hi⟩ := h
  apply flat_injective I
  apply matrixCenter_unique (Detects.image hi)
  · rintro _ ⟨x,hx,rfl⟩
    exact hd x hx I
  · rintro _ ⟨x,hx,rfl⟩
    exact he x hx I

theorem highRank_iff : HighRank S ↔ ¬ LowRank (diffSpan K S) := by
  simp only [LowRank,HighRank,not_forall,not_le]
  constructor
  · rintro ⟨I,z,hz,h⟩
    exact ⟨z,hz,I,h⟩
  · rintro ⟨z,hz,I,h⟩
    exact ⟨I,z,hz,h⟩

theorem center_translate_iff (S : Set (Arr n K)) (D E : Arr n K) :
    IsCenter ((fun x => x-D) '' S) (E-D) ↔ IsCenter S E := by
  constructor
  · intro h x hx
    simpa only [sub_sub_sub_cancel_right] using h (x-D) ⟨x,hx,rfl⟩
  · rintro h _ ⟨x,hx,rfl⟩
    rw [sub_sub_sub_cancel_right]
    exact h _ hx

theorem center_of_zero_span (h0 : diffSpan K S = ⊥) (hn : S.Nonempty) :
    ∃ D, IsCenter S D := by
  obtain ⟨D,hD⟩ := hn
  refine ⟨D, fun x hx I => ?_⟩
  have eq := sub_mem_diffSpan K hx hD
  rw [h0,Submodule.mem_bot] at eq
  rw [eq,show flat I (0 : Arr n K) = 0 from rfl,Matrix.rank_zero]
  exact Nat.zero_le _

end IrreducibleTensorCenters
