/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:39:00 +08:00
-/
import CatLib.HopfAlgebra.YetterDrinfeld.CrossingHalfBraiding

open CategoryTheory MonoidalCategory CatLib CatLib.YetterDrinfeld CatLib.FiniteRightComodule
open scoped TensorProduct ModuleCat

#check crossing
#check crossing_tmul
#check crossing_naturality
#check crossing_tensor
#check crossingInv_tmul
#check crossingEquiv
#check liftedCrossing_naturality
#check liftedCrossing_hexagon
#check liftedCrossing_isIso
#check halfBraidingOfAction
#check halfBraidingOfAction_inv

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    (X : FiniteRightComodule k H)

example {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : H →ₐ[k] Module.End k V) (t : X.obj ⊗[k] V) :
    crossingInv k H ρ X (crossing k H ρ X t) = t :=
  (crossingEquiv k H ρ X).symm_apply_apply t

example (Z : FiniteRightComodule k H) (ρ : H →ₐ[k] Module.End k Z.obj)
    (g : ∀ Y : FiniteRightComodule k H, Y ⊗ Z ⟶ Z ⊗ Y)
    (hg : ∀ (Y : FiniteRightComodule k H) (y : Y.obj) (z : Z.obj),
      tensorEquiv Z Y (linear (g Y) ((tensorEquiv Y Z).symm (y ⊗ₜ[k] z))) =
        actionTensor k H ρ.toLinearMap z (Y.coaction.coact y)) :
    ((halfBraidingOfAction k H Z ρ g hg).β X).inv = g X :=
  halfBraidingOfAction_inv k H Z ρ g hg X

#print axioms CatLib.YetterDrinfeld.crossingEquiv
#print axioms CatLib.YetterDrinfeld.crossing_naturality
#print axioms CatLib.YetterDrinfeld.crossing_tensor
#print axioms CatLib.YetterDrinfeld.liftedCrossing_isIso
#print axioms CatLib.YetterDrinfeld.liftedCrossing_hexagon
#print axioms CatLib.YetterDrinfeld.halfBraidingOfAction
#print axioms CatLib.YetterDrinfeld.halfBraidingOfAction_inv
