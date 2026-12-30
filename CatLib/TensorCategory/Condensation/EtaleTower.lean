/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:48:26 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SeparableExtension
public import CatLib.TensorCategory.Condensation.BimoduleTower

/-! # Separability over a separable condensate in right and local modules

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

theorem RightModules.forget_separable_iff (base : IsSeparableAlgebraObject A)
    (B : Mon (RightModules A)) :
    IsSeparableAlgebraObject ((rightModuleMonad A).forget.mapMon.obj B).X ↔
      IsSeparableAlgebraObject B.X := by
  let J := RightModules.toBraidedBimod (Mon.mk A)
  let U := Bimod.forget (A := Mon.mk A) (B := Mon.mk A)
  let : J.Monoidal := toBraidedBimodMonoidal (Mon.mk A)
  exact (mapComp_iff J U B).trans
    ((Bimodule.forget_separable_iff (J.mapMon.obj B).X base).trans
      (mapMon_iff J (RightModules.toBraidedBimodFullyFaithful (Mon.mk A)) B))

namespace LocalModules

theorem ambientAlgebra_separable_iff (base : IsSeparableAlgebraObject A)
    (B : Mon (LocalModules A)) :
    IsSeparableAlgebraObject ((forget A).mapMon.obj B).X ↔ IsSeparableAlgebraObject B.X := by
  let J := (IsLocalModule A).ι
  exact (mapComp_iff J (rightModuleMonad A).forget B).trans
    ((RightModules.forget_separable_iff A base _).trans
      (mapMon_iff J (IsLocalModule A).fullyFaithfulι B))

variable {A} {B : C} [MonObj B] [IsCommMonObj B] (u : A ⟶ B) [IsMonHom u]

/-- For a separable base algebra, `B` is separable precisely when its
relative multiplication `B ⊗_A B ⟶ B` is separable in the local category. -/
theorem fromExtension_separable_iff (base : IsSeparableAlgebraObject A) :
    IsSeparableAlgebraObject (fromExtension u).X ↔ IsSeparableAlgebraObject B :=
  (ambientAlgebra_separable_iff A base (fromExtension u).toMon).symm.trans
    (monIso_iff (fromExtensionMonIso u))

end LocalModules
end CatLib
