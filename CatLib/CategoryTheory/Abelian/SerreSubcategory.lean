/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:25:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MatrixCoefficientCoend
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Preadditive.LeftExact

/-! # Exact inclusions of Serre subcategories

A Serre class is closed under binary biproducts by extension closure.
Together with the zero object this supplies the finite products needed
for Mathlib's abelian full subcategory. Its inclusion preserves kernels
and cokernels, and therefore is exact.
-/

@[expose] public section
namespace CatLib.SerreSubcategory
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M] (S : ObjectProperty M) [S.IsSerreClass]

/-- Finite products of members of a Serre class belong to the class. -/
scoped instance finiteProducts : S.IsClosedUnderFiniteProducts := by
  have : S.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨G, hG⟩
    let X := G.obj ⟨WalkingPair.left⟩
    let Y := G.obj ⟨WalkingPair.right⟩
    let e : limit G ≅ X ⊞ Y := HasLimit.isoOfNatIso (diagramIsoPair G) ≪≫ (biprod.isoProd X Y).symm
    exact S.prop_of_iso e.symm (S.prop_biprod (hG ⟨.left⟩) (hG ⟨.right⟩))
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- Serre subcategory inclusions are left exact. -/
scoped instance preservesFiniteLimits : PreservesFiniteLimits S.ι := by
  have := S.preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

/-- Serre subcategory inclusions are right exact. -/
scoped instance preservesFiniteColimits : PreservesFiniteColimits S.ι := by
  have := S.preservesCokernels_ι
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- Local finiteness descends along the faithful exact inclusion. -/
scoped instance locallyFinite (k : Type*) [Field k] [Linear k M] [LocallyFinite k M] :
    LocallyFinite k S.FullSubcategory :=
  LocallyFinite.of_faithful_exact k S.ι

/-- An ambient projective which belongs to a Serre class is projective inside it. -/
theorem projective (P : S.FullSubcategory) (h : Projective P.obj) : Projective P :=
  S.ι.projective_of_map_projective h

end CatLib.SerreSubcategory
