/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:21:09 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ExactFactorization
public import CatLib.FusionCategory.Deligne.BraidedLift

/-! # Braided equivalence for mutually centralizing exact factors -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses.ExactFactorization
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
  subBraided productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

/-- If the two factors centralize one another, the multiplication equivalence
preserves their given componentwise braiding, even for degenerate factors. -/
def braidedEquivalence (h : S.ExactFactorization T) (central : S ≤ T.centralizer) :
    LinearBraidedEquivalence k (FusionProduct k S.Category T.Category) C := by
  let P := ofFusion k S.Category T.Category
  let H := multiplication S T
  have c := (S.property_le_iff _).mpr central
  rw [centralizer,centralizerClasses_property] at c
  letI : H.obj.Braided := FusionImage.pairBraided S.property.ι T.property.ι
    (fun x y => c x.obj x.property y.obj y.property)
  letI : (P.lift H).obj.IsEquivalence := h.isEquivalence_lift P
  exact { equiv := (P.lift H).obj.asEquivalence
          braided := braidedLift H
          additive := rightExactFunctor_le_additiveFunctor _ _ _ (P.lift H).property.1
          linear := (P.lift H).property.2 }

end CatLib.ClosedSimpleClasses.ExactFactorization
