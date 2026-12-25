/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:04:29 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.EnvelopeEquivalence

/-! # The regular bimodule and the enveloping algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
open AugmentedHochschild MonoidalCategory
open InternalHochschild
variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
local notation "R" => A ⊗[k] Aᵐᵒᵖ
local notation "U" => ScalarExtension.ground k (R)
local notation "a₀" => algebraObject k A
local notation "E" => iterated k A A

/-- The regular bimodule as a module over the enveloping algebra. -/
abbrev regular := asModule k A A (Bimod.regular (a₀))

theorem regular_tmul (a b x : A) :
    (a ⊗ₜ[k] MulOpposite.op b) • (show regular k A from x) = (show regular k A from a * (x*b)) :=
  rfl

def regularIso : (E).functor.obj (regular k A) ≅ InternalHochschild.regular (a₀) :=
  (Bimodule.toActionModules (a₀) (a₀)).mapIso
    (identifyIso k A A (Bimod.regular (a₀)))

def forgetIso : (U) ≅ (E).functor ⋙
    (Monad.forget (leftMonad (a₀)) ⋙ Monad.forget (rightModuleMonad (a₀).X)) :=
  Iso.refl _

theorem projective_algebra [Module.Projective k A] : Module.Projective k (R) := by
  let : Module.Projective k Aᵐᵒᵖ := Module.Projective.of_equiv' (MulOpposite.opLinearEquiv k)
  infer_instance

theorem projective_underlying [Module.Projective k A] :
    Projective ((U).obj (regular k A)) := by
  let p : Projective (ModuleCat.of k A) :=
    @ModuleCat.projective_of_categoryTheory_projective _ _ _ (inferInstanceAs (Module.Projective k A))
  exact Projective.of_iso (identify k A A (Bimod.regular (a₀))).toModuleIso.symm p

end CatLib.Enveloping
