/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:42:51 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Central
public import CatLib.TensorCategory.Center.Schauenburg.CentralAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Bimodules over a possibly noncommutative central algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Schauenburg MonObj
variable (B : Center C) [MonObj B]

/-- The half-braiding commutes the two tensor translations. -/
def centralTranslation : tensorLeft (carrier B) ≅ tensorRight (carrier B) :=
  NatIso.ofComponents B.2.β (fun f => B.2.naturality f)

@[reassoc] theorem centralTranslation_unit (X : C) :
    insertLeft (carrier B) X ≫ (centralTranslation B).hom.app X = insert (carrier B) X := by
  change ((λ_ X).inv ≫ η[B].f ▷ X) ≫ (B.2.β X).hom = _
  rw [assoc, η[B].comm]
  change (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ η[B].f = _
  rw [assoc, Iso.inv_hom_id_assoc]
  rfl

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- For an algebra in the center, faithful flatness on the left
already implies equivalence with the center of its bimodules. -/
def centralAlgebraEquivalence [HasEqualizers C]
    [PreservesLimitsOfShape WalkingParallelPair (tensorLeft (carrier B))]
    [(tensorLeft (carrier B)).ReflectsIsomorphisms] :
    BraidedEquivalence (Center C) (Center (Modules (carrier B))) :=
  centralEquivalence (carrier B) (centralTranslation B) (centralTranslation_unit B)

end CatLib.BimoduleCenter
