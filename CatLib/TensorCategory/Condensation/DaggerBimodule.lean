/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:03:35 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.CoisometricAction
public import CatLib.TensorCategory.Module.TransportActions
public import CatLib.TensorCategory.Unitary.ReverseTensor
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-! # Dagger bimodules over a normalized Q-system

A left action is a right action with tensor factors reversed. The two
coisometry conditions thus give adjoint intertwiners by the same
one-sided Frobenius argument.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonObj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The left action of a bimodule, viewed in the reversed tensor category. -/
def Bimodule.leftAsRight {R S : Mon C} (M : Bimod R S) : RightModules (mop R.X) :=
  RightModules.ofAction (X := mop M.X) {
    act := M.actLeft.mop
    unit := Quiver.Hom.unmop_inj M.one_actLeft
    assoc := Quiver.Hom.unmop_inj M.left_assoc }

namespace IsNormalizedQSystem
variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
    [DaggerCategory C] [DaggerLinear C] [IsProperDagger C] [UnitaryMonoidalCategory C]
    {A : C} [MonObj A] (h : IsNormalizedQSystem A)
attribute [local instance] DaggerCategory.reverseTensor UnitaryMonoidalCategory.reverseTensor
  DaggerLinear.reverseTensor IsProperDagger.reverseTensor

include h in
theorem reverseTensor : IsNormalizedQSystem (mop A) :=
  IsCoisometry.normalizedQSystem (Quiver.Hom.unmop_inj h.special)

local notation "B" => Mon.mk A

/-- The two module restrictions are dagger-compatible. -/
def daggerBimodule : ObjectProperty (Bimod (B) (B)) := fun M =>
  h.reverseTensor.daggerModule (Bimodule.leftAsRight M) ∧ h.daggerModule (Bimodule.right M)

theorem daggerBimodule_iff (M : Bimod (B) (B)) :
    h.daggerBimodule M ↔ IsCoisometry M.actLeft ∧ IsCoisometry M.actRight := by
  rw [daggerBimodule,h.reverseTensor.daggerModule_iff_coisometry,h.daggerModule_iff_coisometry]
  exact and_congr ⟨fun a => congrArg Quiver.Hom.unmop a, fun a => Quiver.Hom.unmop_inj a⟩ Iff.rfl

def bimoduleAdjoint {M N : Bimod (B) (B)} (m : h.daggerBimodule M)
    (n : h.daggerBimodule N) (f : M ⟶ N) : N ⟶ M where
  hom := dagger f.hom
  left_act_hom := by
    let g : Bimodule.leftAsRight M ⟶ Bimodule.leftAsRight N :=
      ⟨f.hom.mop, Quiver.Hom.unmop_inj f.left_act_hom.symm⟩
    exact congrArg Quiver.Hom.unmop (h.reverseTensor.dagger_linear m.1 n.1 g).symm
  right_act_hom := by
    let g : Bimodule.right M ⟶ Bimodule.right N := ⟨f.hom, f.right_act_hom.symm⟩
    exact (h.dagger_linear m.2 n.2 g).symm

instance daggerBimoduleDagger : DaggerCategory h.daggerBimodule.FullSubcategory where
  dagger {M N} f := ObjectProperty.homMk (h.bimoduleAdjoint M.property N.property f.hom)
  dagger_id X := ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ (DaggerCategory.dagger_id X.obj.X))
  dagger_comp f g := ObjectProperty.hom_ext _ (Bimod.hom_ext _ _
    (DaggerCategory.dagger_comp f.hom.hom g.hom.hom))
  dagger_dagger f := ObjectProperty.hom_ext _ (Bimod.hom_ext _ _
    (DaggerCategory.dagger_dagger f.hom.hom))

end IsNormalizedQSystem
end CatLib
