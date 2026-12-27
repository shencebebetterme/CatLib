/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.RootSum

@[expose] public section
namespace CatLib.QuantumGroup.CartanDatum

section Choose

variable {α : Type*} [PartialOrder α] [Zero α] {S : Set α} {a : α}

/-- A choice of a greatest element of a set is its greatest element. -/
theorem dite_choose_eq_of_isGreatest [Decidable (∃ a ∈ S, ∀ b ∈ S, b ≤ a)] (h : IsGreatest S a) :
    (if h : ∃ a ∈ S, ∀ b ∈ S, b ≤ a then h.choose else 0) = a := by
  have h' : ∃ a ∈ S, ∀ b ∈ S, b ≤ a := ⟨a, h.1, fun _ hb => h.2 hb⟩
  rw [dite_eq_left h']
  exact IsGreatest.unique ⟨h'.choose_spec.1, fun b hb => h'.choose_spec.2 b hb⟩ h

end Choose

section
variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The short roots: the roots of least square length `(β, β)`.  If all roots have the same
length, every root is short. -/
def shortRoots : Set (I → ℤ) :=
  {β | β ∈ C.roots ∧ ∀ γ ∈ C.roots, C.rootNorm β ≤ C.rootNorm γ}

open Classical in
/-- The greatest element of a set `S` of elements of the root lattice, for the order in which
`β ≤ γ` when `γ - β` is a nonnegative combination of simple roots; it is `0` when `S` has no
greatest element.  A greatest element is unique, as the order is antisymmetric. -/
noncomputable def greatestRoot (S : Set (I → ℤ)) : I → ℤ :=
  if h : ∃ θ ∈ S, ∀ β ∈ S, β ≤ θ then h.choose else 0

/-- The highest root `θ` of a Cartan datum: the root that is greatest in the order on roots,
in which `β ≤ γ` when `γ - β` is a nonnegative combination of simple roots.  For an
indecomposable datum of finite type it is a long root, and its weight is dominant.

See more: sawin-roots-of-unity p.6
Convention: if the datum has no greatest root (it is decomposable, or not of finite type), the value is `0`. -/
noncomputable def highestRoot : I → ℤ :=
  greatestRoot C.roots

/-- The highest short root `φ` of a Cartan datum: the short root that is greatest in the order
on roots.  For an indecomposable datum of finite type its weight is dominant; it is the highest
root when all roots have the same length.  Short roots are those of least length in the whole
datum: if one component of a decomposable datum of finite type holds them all, the value is the
highest short root of that component, and if two components hold some, no short root is
greatest.

See more: sawin-roots-of-unity p.6
Convention: if the datum has no greatest short root (it is decomposable, or not of finite type), the value is `0`. -/
noncomputable def highestShortRoot : I → ℤ :=
  greatestRoot C.shortRoots

end

section
variable {I : Type*}

/-- The greatest element of a set of root lattice elements, if there is one, is the value of
`greatestRoot`. -/
theorem greatestRoot_eq_of_isGreatest {S : Set (I → ℤ)} {θ : I → ℤ} (h : IsGreatest S θ) :
    greatestRoot S = θ := by
  classical
  exact dite_choose_eq_of_isGreatest h

/-- If a set of root lattice elements has no greatest element, the value of `greatestRoot` is
`0`. -/
theorem greatestRoot_eq_zero {S : Set (I → ℤ)} (h : ¬ ∃ θ, IsGreatest S θ) :
    greatestRoot S = 0 := by
  rw [greatestRoot, dite_eq_right]
  rintro ⟨θ, h1, h2⟩
  exact h ⟨θ, h1, fun β hβ => h2 β hβ⟩

/-- If a set of root lattice elements has a greatest element, `greatestRoot` is that element. -/
theorem isGreatest_greatestRoot {S : Set (I → ℤ)} (h : ∃ θ, IsGreatest S θ) :
    IsGreatest S (greatestRoot S) := by
  obtain ⟨θ, hθ⟩ := h
  rw [greatestRoot_eq_of_isGreatest hθ]
  exact hθ

variable [Fintype I] (C : CartanDatum I)

/-- The highest root is the greatest root, if there is one. -/
theorem highestRoot_eq_of_isGreatest {θ : I → ℤ} (h : IsGreatest C.roots θ) :
    C.highestRoot = θ :=
  greatestRoot_eq_of_isGreatest h

/-- If all roots have the same square length, every root is short. -/
theorem shortRoots_eq_roots (h : ∀ β ∈ C.roots, ∀ γ ∈ C.roots, C.rootNorm β = C.rootNorm γ) :
    C.shortRoots = C.roots :=
  Set.ext fun β => ⟨fun hβ => hβ.1, fun hβ => ⟨hβ, fun γ hγ => (h β hβ γ hγ).le⟩⟩

end

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In a datum of finite type, a maximal element of a set of roots that is stable under the
simple reflections has a dominant weight. -/
theorem IsFiniteType.toWeight_nonneg_of_maximal [DecidableEq I] {S : Set (I → ℤ)}
    (hstable : ∀ i, ∀ β ∈ S, C.rootReflection i β ∈ S) {θ : I → ℤ} (hθ : Maximal (· ∈ S) θ)
    (i : I) : 0 ≤ C.toWeight θ i := by
  by_contra hneg
  have hle : θ ≤ C.rootReflection i θ := fun j => by
    by_cases hj : j = i
    · subst hj
      simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      omega
    · simp [rootReflection, Pi.single_eq_of_ne hj]
  have h := hθ.2 (hstable i θ hθ.1) hle i
  simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h
  omega

/-- In an indecomposable datum of finite type, all coefficients of a maximal element of a set
of roots that is stable under the simple reflections are positive. -/
theorem IsFiniteType.pos_of_maximal [DecidableEq I] (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) {S : Set (I → ℤ)} (hSr : S ⊆ C.roots)
    (hstable : ∀ i, ∀ β ∈ S, C.rootReflection i β ∈ S) {θ : I → ℤ} (hθ : Maximal (· ∈ S) θ)
    (i : I) : 0 < θ i := by
  have hdom := IsFiniteType.toWeight_nonneg_of_maximal hstable hθ
  have hθ0 : θ ≠ 0 := ne_zero_of_mem_roots (hSr hθ.1)
  have hd : ∀ j, (0 : ℤ) < C.d j := fun j => by exact_mod_cast C.pos j
  have hnonneg : 0 ≤ θ := by
    rcases hC.nonneg_or_nonpos_of_mem_roots (hSr hθ.1) with h | h
    · exact h
    · exfalso
      have h1 : C.rootNorm θ ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j)
          (mul_nonneg (hd j).le (hdom j))
      have h2 := hC θ hθ0
      omega
  have hJ := hind.2 (Finset.univ.filter fun j => 0 < θ j) ?_ ?_
  · have hi := Finset.mem_univ i
    rw [← hJ] at hi
    exact (Finset.mem_filter.mp hi).2
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hθ0
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hnonneg j) (Ne.symm hj)⟩⟩
  · intro j hj l hl
    by_contra hjl
    have hθj : 0 < θ j := (Finset.mem_filter.mp hj).2
    have hθl : θ l = 0 := by
      have h1 : ¬ 0 < θ l := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      have h2 := hnonneg l
      simp only [Pi.zero_apply] at h2
      omega
    have hlj : l ≠ j := by
      rintro rfl
      omega
    have hneg : C.A l j < 0 :=
      lt_of_le_of_ne (C.offDiag_nonpos l j hlj) fun h => hjl ((C.zero_iff j l).mpr h)
    have h3 : C.toWeight θ l < 0 := by
      rw [toWeight_apply]
      refine Finset.sum_neg' (fun k _ => ?_) ⟨j, Finset.mem_univ j, mul_neg_of_pos_of_neg hθj hneg⟩
      by_cases hk : k = l
      · subst hk
        rw [hθl, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hnonneg k) (C.offDiag_nonpos l k (Ne.symm hk))
    have h4 := hdom l
    omega

/-- In an indecomposable datum of finite type, a nonempty set of roots that is stable under the
simple reflections of the root lattice has a greatest element, for the order in which `β ≤ γ`
when `γ - β` is a nonnegative combination of simple roots. -/
theorem IsFiniteType.exists_isGreatest_of_stable [DecidableEq I] (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) {S : Set (I → ℤ)} (hne : S.Nonempty) (hSr : S ⊆ C.roots)
    (hstable : ∀ i, ∀ β ∈ S, C.rootReflection i β ∈ S) : ∃ θ, IsGreatest S θ := by
  have hfin : S.Finite := hC.finite_roots.subset hSr
  have hd : ∀ j, (0 : ℤ) < C.d j := fun j => by exact_mod_cast C.pos j
  have huniq : ∀ θ θ' : I → ℤ, Maximal (· ∈ S) θ → Maximal (· ∈ S) θ' → θ' = θ := by
    intro θ θ' hθ hθ'
    by_contra hne'
    have hdom := IsFiniteType.toWeight_nonneg_of_maximal hstable hθ
    have hpos' := hC.pos_of_maximal hind hSr hstable hθ'
    have hform : 0 < C.form θ' (C.toWeight θ) := by
      obtain ⟨j, hj⟩ : ∃ j, C.toWeight θ j ≠ 0 := by
        by_contra hall
        have h0 : C.toWeight θ = C.toWeight 0 := by
          rw [toWeight_zero]
          exact funext fun j => not_not.mp fun hj => hall ⟨j, hj⟩
        exact ne_zero_of_mem_roots (hSr hθ.1) (hC.toWeight_injective h0)
      refine Finset.sum_pos' (fun k _ => mul_nonneg (hpos' k).le (mul_nonneg (hd k).le (hdom k)))
        ⟨j, Finset.mem_univ j, mul_pos (hpos' j) (mul_pos (hd j) ?_)⟩
      exact lt_of_le_of_ne (hdom j) (Ne.symm hj)
    have hroot := hC.sub_mem_roots (hSr hθ'.1) (hSr hθ.1) hform hne'
    rcases hC.nonneg_or_nonpos_of_mem_roots hroot with h | h
    · have h1 : θ ≤ θ' := fun j => by
        have := h j
        simp only [Pi.zero_apply, Pi.sub_apply] at this
        exact sub_nonneg.mp this
      exact hne' (le_antisymm (hθ.2 hθ'.1 h1) h1)
    · have h1 : θ' ≤ θ := fun j => by
        have := h j
        simp only [Pi.zero_apply, Pi.sub_apply] at this
        exact sub_nonpos.mp this
      exact hne' (le_antisymm h1 (hθ'.2 hθ.1 h1))
  obtain ⟨β₀, hβ₀⟩ := hne
  obtain ⟨θ, -, hθ⟩ := hfin.exists_le_maximal hβ₀
  refine ⟨θ, hθ.1, fun β hβ => ?_⟩
  obtain ⟨θ', hle, hθ'⟩ := hfin.exists_le_maximal hβ
  rwa [huniq θ θ' hθ hθ'] at hle

/-- An indecomposable datum of finite type has a greatest root. -/
theorem IsFiniteType.exists_isGreatest_roots (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    ∃ θ, IsGreatest C.roots θ := by
  classical
  obtain ⟨i⟩ := hind.1
  exact hC.exists_isGreatest_of_stable hind ⟨_, C.single_mem_roots i⟩ subset_rfl
    fun i _ hβ => C.rootReflection_mem_roots i hβ

/-- An indecomposable datum of finite type has a greatest short root. -/
theorem IsFiniteType.exists_isGreatest_shortRoots (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) : ∃ φ, IsGreatest C.shortRoots φ := by
  classical
  have : Nonempty I := hind.1
  obtain ⟨i₀, hmin⟩ := Finite.exists_min C.d
  refine hC.exists_isGreatest_of_stable hind ⟨Pi.single i₀ 1, C.single_mem_roots i₀, ?_⟩
    (fun _ h => h.1) fun i β hβ => ⟨C.rootReflection_mem_roots i hβ.1, fun γ hγ => ?_⟩
  · intro γ hγ
    obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
    rw [rootNorm_single, hj]
    have := hmin j
    omega
  · rw [rootNorm_rootReflection]
    exact hβ.2 γ hγ

/-- The highest root of an indecomposable datum of finite type is its greatest root. -/
theorem IsFiniteType.isGreatest_highestRoot (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    IsGreatest C.roots C.highestRoot :=
  isGreatest_greatestRoot (hC.exists_isGreatest_roots hind)

/-- The highest short root of an indecomposable datum of finite type is its greatest short
root. -/
theorem IsFiniteType.isGreatest_highestShortRoot (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) : IsGreatest C.shortRoots C.highestShortRoot :=
  isGreatest_greatestRoot (hC.exists_isGreatest_shortRoots hind)

end CatLib.QuantumGroup.CartanDatum
