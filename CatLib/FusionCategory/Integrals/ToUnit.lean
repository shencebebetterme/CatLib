/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:11:34 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Actions
public import CatLib.FusionCategory.Characters.Separation

/-! # Reduction of the Maschke criterion to the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
variable {D : C}
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "B" => Sigma.fst (I.obj D)
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

/-- A left or right integral. -/
def Integral (t : 𝟙_ C ⟶ B) : Prop :=
  LeftInvariant (leftAction a D) ε₀ t ∨ RightInvariant (rightAction a D) ε₀ t

/-- The unit case with both actions expressed by the same multiplication. -/
def UnitIntegral (t : 𝟙_ C ⟶ A) : Prop :=
  LeftInvariant m ε₀ t ∨ RightInvariant m ε₀ t

theorem right_map (g : D ⟶ 𝟙_ C) :
    rightAction a D ≫ (I.map g).f = (I.map g).f ▷ A ≫ m := by
  let M := MonObj.mul (X := (TensorFunctor.inducedUnitAlgebra a).X)
  suffices ((inducedModules a).obj D).a ≫ I.map g = I.map g ▷ I.obj (𝟙_ C) ≫ M from
    congrArg Center.Hom.f this
  apply (a.homEquiv _ _).symm.injective
  change (rightAction a D ≫ (I.map g).f) ≫ ε₀ = ((I.map g).f ▷ A ≫ m) ≫ ε₀
  erw [assoc, a.counit.naturality, ← assoc, right_counit, assoc ((I.map g).f ▷ _),
    inducedUnit_mul_counit, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    assoc (ε₀ ▷ _),
    ← comp_whiskerRight_assoc, a.counit.naturality g, comp_whiskerRight, assoc _ (((𝟭 C).map g) ▷ _),
    ← whisker_exchange_assoc ((𝟭 C).map g) ε₀]
  monoidal

theorem left_map (g : D ⟶ 𝟙_ C) :
    leftAction a D ≫ (I.map g).f = A ◁ (I.map g).f ≫ m := by
  let M := MonObj.mul (X := (TensorFunctor.inducedUnitAlgebra a).X)
  let L := (β_ (I.obj D) (I.obj (𝟙_ C))).inv ≫ ((inducedModules a).obj D).a
  suffices L ≫ I.map g = I.obj (𝟙_ C) ◁ I.map g ≫ M from congrArg Center.Hom.f this
  apply (a.homEquiv _ _).symm.injective
  change (leftAction a D ≫ (I.map g).f) ≫ ε₀ = (A ◁ (I.map g).f ≫ m) ≫ ε₀
  erw [assoc, a.counit.naturality, ← assoc, left_counit, assoc (A ◁ _),
    inducedUnit_mul_counit, tensorHom_def', tensorHom_def', assoc (_ ◁ ε₀),
    ← whiskerLeft_comp_assoc, a.counit.naturality g, whiskerLeft_comp, assoc _ (_ ◁ (𝟭 C).map g),
    whisker_exchange_assoc ε₀ ((𝟭 C).map g)]
  monoidal

theorem Integral.toUnit {t : 𝟙_ C ⟶ B} (h : Integral a t) (g : D ⟶ 𝟙_ C) :
    UnitIntegral a (t ≫ (I.map g).f) := by
  rcases h with h|h
  · left
    unfold LeftInvariant at *
    erw [whiskerLeft_comp, assoc, ← left_map, ← assoc, h, assoc, assoc]
  · right
    unfold RightInvariant at *
    erw [comp_whiskerRight, assoc, ← right_map, ← assoc, h, assoc, assoc]

omit [RigidCategory C] in
theorem unit_augmentation {t : 𝟙_ C ⟶ B} (g : D ⟶ 𝟙_ C) :
    (t ≫ (I.map g).f) ≫ ε₀ = t ≫ a.counit.app D ≫ g := by
  erw [assoc, a.counit.naturality g]
  rfl

end CatLib.FusionCenter.Integrals
