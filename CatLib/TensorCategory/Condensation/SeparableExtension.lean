/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:12:56 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.ExtensionEquivalence
public import CatLib.TensorCategory.Condensation.BimoduleAlgebra
public import CatLib.TensorCategory.Module.SeparableReflection

/-! # Reflecting separability in right and local modules

Both forgetful functors factor through fully faithful tensor embeddings
into bimodules. No commutativity is needed for the algebra being tested.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits IsSeparableAlgebraObject
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

theorem RightModules.separable_of_forget (B : Mon (RightModules A))
    (h : IsSeparableAlgebraObject ((rightModuleMonad A).forget.mapMon.obj B).X) :
    IsSeparableAlgebraObject B.X := by
  let J := RightModules.toBraidedBimod (Mon.mk A)
  let U := Bimod.forget (A := Mon.mk A) (B := Mon.mk A)
  let : J.Monoidal := toBraidedBimodMonoidal (Mon.mk A)
  apply (mapMon_iff J (RightModules.toBraidedBimodFullyFaithful (Mon.mk A)) B).mp
  exact Bimodule.separable_of_forget _ ((mapComp_iff J U B).mp h)

namespace LocalModules

theorem separable_of_ambientAlgebra (B : Mon (LocalModules A))
    (h : IsSeparableAlgebraObject ((forget A).mapMon.obj B).X) :
    IsSeparableAlgebraObject B.X := by
  let J := (IsLocalModule A).ι
  apply (mapMon_iff J (IsLocalModule A).fullyFaithfulι B).mp
  exact RightModules.separable_of_forget A _
    ((mapComp_iff J (rightModuleMonad A).forget B).mp h)

/-- A local algebra is recovered from its ambient extension. -/
def liftUnderIso (B : CommMon (LocalModules A)) :
    liftUnder ((toExtensions A).obj B) ≅ B :=
  (toExtensionsFullyFaithful A).preimageIso (fromExtensionIso _)

variable {A} {B : C} [MonObj B] [IsCommMonObj B] (u : A ⟶ B) [IsMonHom u]

/-- Forgetting the lifted extension recovers the original algebra. -/
def fromExtensionMonIso :
    (forget A).mapMon.obj (fromExtension u).toMon ≅ Mon.mk B := by
  let D : Under (CommMon.mk A) :=
    Under.mk (CommMon.homMk (A := CommMon.mk A) (B := CommMon.mk B) {hom := u})
  exact (Under.forget _ ⋙ CommMon.forget₂Mon C).mapIso (fromExtensionIso D)

/-- A separable commutative algebra over `A` stays separable in `C_A⁰`. -/
theorem fromExtension_separable (sep : IsSeparableAlgebraObject B) :
    IsSeparableAlgebraObject (fromExtension u).X :=
  separable_of_ambientAlgebra A (fromExtension u).toMon
    (of_monIso (fromExtensionMonIso u).symm sep)

end LocalModules
end CatLib
