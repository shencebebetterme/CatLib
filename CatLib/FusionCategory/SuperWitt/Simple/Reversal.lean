/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:10:33 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryRestriction
public import CatLib.FusionCategory.SuperWitt.Simple.Intrinsic

/-! # Transport of subcategories by braided equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {k C D : Type*} [Field k] [IsAlgClosed k]
  [Category* C] [BraidedFusionCategory k C] [Category* D] [BraidedFusionCategory k D]
  (e : LinearBraidedEquivalence k C D)
local notation "Q" => comapEquivalence k e.equiv

theorem comap_pointed : Q (invertibles k D) = invertibles k C :=
  comap_invertibles k e.equiv

theorem comap_centralizer (T : ClosedSimpleClasses k D) :
    Q T.centralizer = (Q T).centralizer :=
  (centralizer_comapEquivalence k e.equiv T).symm

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

def restrict_equiv (T : ClosedSimpleClasses k D) :
    LinearBraidedEquivalence k (Q T).Category T.Category :=
  e.restrictSubcategory _ _ rfl

end CatLib.SuperWitt
