/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Piecewise linear homeomorphisms of polyhedra that are restrictions of linear maps.
-/
public import CatLib.Topology.SimplicialComplex.LinearImage
public import CatLib.Topology.SimplicialComplex.OnFinsupp
public import CatLib.Topology.SimplicialComplex.SingularManifold
public import CatLib.Topology.PiecewiseLinear.CombinatorialManifold.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
/-! # Piecewise linear homeomorphisms from linear maps -/

open Set

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- A map on the polyhedron of a complex with finitely many faces that agrees with a linear map
is piecewise linear. -/
theorem isPLMap_of_linear {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (Φ : E →ₗ[ℝ] F)
    {f : K.space → F} (hf : ∀ x, f x = Φ x) : K.IsPLMap f :=
  ⟨hK, K, hK, rfl, fun _ _ => ⟨Φ.toAffineMap, fun x _ => hf x⟩⟩

/-- If the linear map `Φ` restricts to a bijection from the polyhedron of `K` to that of `L`, a
map on the polyhedron of `L` that inverts `Φ` is piecewise linear: it is affine on the image of
each face of `K`. -/
theorem isPLMap_of_linear_bijOn {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (Φ : E →ₗ[ℝ] F) (h : BijOn Φ K.space L.space)
    {g : L.space → E} (hg : ∀ y, g y ∈ K.space ∧ Φ (g y) = y) : L.IsPLMap g := by
  classical
  refine ⟨hL, K.imageOfInjOn Φ h.injOn, finite_faces_imageOfInjOn _ _ _ hK, ?_, ?_⟩
  · rw [space_imageOfInjOn, h.image_eq]
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha⟩ := (convex_convexHull ℝ (s : Set E)).exists_affineMap_leftInverse_of_injOn Φ
      (h.injOn.mono (K.convexHull_subset_space hs))
    refine ⟨a, fun y hy => ?_⟩
    rw [Finset.coe_image, ← Φ.image_convexHull] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hgy : g y = x :=
      h.injOn (hg y).1 (K.convexHull_subset_space hs hx) ((hg y).2.trans hxy.symm)
    rw [hgy, ← hxy, ha x hx]

/-- A linear map that restricts to a bijection between the polyhedra of two complexes with
finitely many faces is a piecewise linear homeomorphism between them. -/
noncomputable def PLEquiv.ofLinearBijOn {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (Φ : E →ₗ[ℝ] F) (h : BijOn Φ K.space L.space) :
    PLEquiv K L where
  toEquiv := h.equiv Φ
  isPLMap_toFun := isPLMap_of_linear hK Φ fun _ => rfl
  isPLMap_invFun := isPLMap_of_linear_bijOn hK hL Φ h fun y =>
    ⟨((h.equiv Φ).symm y).2, congrArg Subtype.val ((h.equiv Φ).apply_symm_apply y)⟩

/-! ### Images under injective linear maps -/

end Geometry.SimplicialComplex
