/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:29:08 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.InvariantMetric
public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.FusionCategory.ObjectPresentation
public import CatLib.CategoryTheory.Dagger.Positive
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Finite dimensional unitary representations

An object is an ordinary finite dimensional representation together with
an invariant metric. The morphisms are all intertwiners. Forgetting the
metric is a strict linear tensor equivalence, and the Hilbert adjoint of
an intertwiner is again an intertwiner.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000
set_option synthInstance.maxSize 4096

variable (G : Type) [Group G] [Finite G]

/-- The metric on a tensor product is the Hilbert product. Rigidity
itself only requires a lift of the dual object. -/
def metricPresentation : ObjectPresentation ℂ (FDRep ℂ G) where
  Label := InvariantMetric
  choose := InvariantMetric.choose
  unit := InvariantMetric.one G
  tensor := InvariantMetric.tensor
  left _ := InvariantMetric.choose _
  right _ := InvariantMetric.choose _

abbrev UnitaryRep := (metricPresentation G).Obj

namespace UnitaryRep

abbrev forget : UnitaryRep G ⥤ FDRep ℂ G := (metricPresentation G).eval

/-- The equivalence acts on a morphism by the same intertwining map. -/
abbrev equivalence : UnitaryRep G ≌ FDRep ℂ G := (metricPresentation G).equivalence

variable {G} {X Y Z : UnitaryRep G}

abbrev metric (X : UnitaryRep G) : InvariantMetric ((forget G).obj X) :=
  (metricPresentation G).label X

abbrev space (X : UnitaryRep G) := (metric X).Space

/-- The linear map between the underlying finite dimensional Hilbert spaces. -/
def linear (f : X ⟶ Y) : space X →ₗ[ℂ] space Y := f.hom.hom.hom.hom

theorem hom_ext {f g : X ⟶ Y} (e : linear f = linear g) : f = g :=
  InducedCategory.hom_ext (Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext e)))

theorem intertwines (f : X ⟶ Y) (g : G) (x : space X) :
    linear f ((metric X).isometry g x) = (metric Y).isometry g (linear f x) :=
  congrArg (fun t => t.hom.hom x) (f.hom.comm g)

theorem isometry_surjective (X : UnitaryRep G) (g : G) :
    Function.Surjective ((metric X).isometry g) := by
  intro x
  refine ⟨(metric X).isometry g⁻¹ x,?_⟩
  let V := (forget G).obj X
  change V.ρ g (V.ρ g⁻¹ x) = x
  rw [← Module.End.mul_apply, ← map_mul,mul_inv_cancel,map_one]
  rfl

/-- Equivariance of the adjoint follows by testing against vectors in
the image of a group element, which is surjective. -/
theorem adjoint_intertwines (f : X ⟶ Y) (g : G) (y : space Y) :
    LinearMap.adjoint (linear f) ((metric Y).isometry g y) =
      (metric X).isometry g (LinearMap.adjoint (linear f) y) := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨v,rfl⟩ := isometry_surjective X g x
  rw [LinearMap.adjoint_inner_right,intertwines,LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map,LinearMap.adjoint_inner_right]

/-- The adjoint with the invariant inner products on source and target. -/
def adjoint (f : X ⟶ Y) : Y ⟶ X := by
  refine InducedCategory.homMk
    ⟨InducedCategory.homMk (ModuleCat.ofHom (LinearMap.adjoint (linear f))),?_⟩
  intro g
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext (adjoint_intertwines f g)

instance daggerCategory : DaggerCategory (UnitaryRep G) where
  dagger := adjoint
  dagger_id X := hom_ext (LinearMap.adjoint_id (𝕜 := ℂ) (E := space X))
  dagger_comp f g := hom_ext (LinearMap.adjoint_comp (linear g) (linear f))
  dagger_dagger f := hom_ext (LinearMap.adjoint_adjoint (linear f))

theorem linear_dagger (f : X ⟶ Y) :
    linear (dagger f) = LinearMap.adjoint (linear f) := rfl

instance daggerLinear : DaggerLinear (UnitaryRep G) where
  add f g := hom_ext (map_add LinearMap.adjoint (linear f) (linear g))
  smul z f := hom_ext (map_smulₛₗ LinearMap.adjoint z (linear f))

end UnitaryRep
end CatLib.FiniteGroupRepresentations
