/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The standard realisation of an abstract simplicial complex: its faces and its polyhedron.
-/
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
/-! # The standard realisation of an abstract simplicial complex -/

namespace Geometry.SimplicialComplex

variable {ι : Type*}

/-- The basis vectors `Finsupp.single i 1` of `ι →₀ ℝ` are pairwise distinct. -/
theorem single_one_injective : Function.Injective fun i : ι => Finsupp.single i (1 : ℝ) :=
  Finsupp.single_left_injective one_ne_zero

variable [DecidableEq ι]

/-- A set of basis vectors is a face of the standard realisation of `P` exactly when its index
set is a face of `P`. -/
theorem image_single_mem_faces_onFinsupp (P : PreAbstractSimplicialComplex ι) (u : Finset ι) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ u ∈ P.faces :=
  ⟨fun ⟨_, hw, h⟩ => Finset.image_injective single_one_injective h ▸ hw, fun h => ⟨u, h, rfl⟩⟩

/-- Every face of the standard realisation of `P` is the set of basis vectors indexed by a face
of `P`. -/
theorem exists_image_single_eq_of_mem_faces_onFinsupp {P : PreAbstractSimplicialComplex ι}
    {t : Finset (ι →₀ ℝ)} (ht : t ∈ (onFinsupp (𝕜 := ℝ) P).faces) :
    ∃ u ∈ P.faces, (u.image fun i => Finsupp.single i (1 : ℝ)) = t :=
  ht

/-- The convex hull of the basis vectors indexed by a finite set `s`: the vectors whose
coordinates are nonnegative, vanish off `s` and sum to `1`. -/
theorem mem_convexHull_image_single (s : Finset ι) (y : ι →₀ ℝ) :
    y ∈ convexHull ℝ ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset (ι →₀ ℝ)) :
        Set (ι →₀ ℝ)) ↔
      (∀ i, 0 ≤ y i) ∧ ∑ i ∈ s, y i = 1 ∧ ∀ i, i ∉ s → y i = 0 := by
  constructor
  · intro hy
    have hconv : Convex ℝ {y : ι →₀ ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i ∈ s, y i = 1 ∧
        ∀ i, i ∉ s → y i = 0} := by
      intro x hx z hz a c ha hc hac
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hz.1 i))
      · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hz.2.1]
        linarith
      · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hx.2.2 i hi, hz.2.2 i hi]
        ring
    refine convexHull_min ?_ hconv hy
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    · simp only [Finsupp.single_apply]
      rw [Finset.sum_ite_eq, ite_eq_left hj]
    · rw [Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hi hj
  · rintro ⟨h0, h1, hs⟩
    have hy : y = ∑ i ∈ s, y i • Finsupp.single i (1 : ℝ) := by
      ext j
      rw [Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs with hj
      · rfl
      · exact hs j hj
    rw [hy]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1 fun i hi => ?_
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))

/-- The polyhedron of the standard realisation of `P` in coordinates: the vectors with
nonnegative coordinates that vanish off some face of `P` and sum to `1` over it. -/
theorem mem_space_onFinsupp (P : PreAbstractSimplicialComplex ι) (y : ι →₀ ℝ) :
    y ∈ (onFinsupp (𝕜 := ℝ) P).space ↔
      ∃ s ∈ P.faces, (∀ i, 0 ≤ y i) ∧ ∑ i ∈ s, y i = 1 ∧ ∀ i, i ∉ s → y i = 0 := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨t, ht, hy⟩
    obtain ⟨s, hs, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact ⟨s, hs, (mem_convexHull_image_single s y).1 hy⟩
  · rintro ⟨s, hs, hy⟩
    exact ⟨_, (image_single_mem_faces_onFinsupp P s).2 hs, (mem_convexHull_image_single s y).2 hy⟩

end Geometry.SimplicialComplex
