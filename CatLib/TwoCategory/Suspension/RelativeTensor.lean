/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:30:57 +08:00
-/
module

public import CatLib.TensorCategory.Bimodule.LeftModSemisimple
public import CatLib.TensorCategory.Exterior.Balanced
public import CatLib.TensorCategory.Module.ActionModulesLinear
public import CatLib.TensorCategory.Module.RelativeDeligneSource
public import CatLib.TensorCategory.Module.SeparableTensor
public import CatLib.CategoryTheory.Bicategory.DeloopBimod

/-! # Relative Deligne products of the modules in a suspension

Use the exterior product for algebras of the action monad, with its
balanced universal property, in the bundled module categories of the
suspension. The right action on the first module category is the one
used in the bimodule pseudofunctor. The left action on the second uses
the given braiding. See quantum-topology 4934c65, R1412 and R1605,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Suspension

open CategoryTheory Bicategory MonoidalCategory MonObj
open LeftActionModules
open scoped LeftActionModules.Braided
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Tensor the underlying modules, using the same middle crossing as
the algebra multiplication. -/
def exterior (A B : C) [MonObj A] [MonObj B] :
    Mod C A × Mod C B ⥤ Mod C (A ⊗ B) :=
  (fromMod C A).prod (fromMod C B) ⋙ LeftActionModules.Braided.product A B ⋙ toMod C (A ⊗ B)

variable {A B : C} [MonObj A] [MonObj B]

theorem exterior_obj (X : Mod C A) (Y : Mod C B) :
    ((exterior A B).obj (X,Y)).X = X.X ⊗ Y.X := rfl

theorem exterior_map {X X' : Mod C A} {Y Y' : Mod C B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((exterior A B).map (CategoryTheory.Prod.mkHom f g)).hom = f.hom ⊗ₘ g.hom :=
  LeftActionModules.Braided.product_map ((fromMod C A).map f) ((fromMod C B).map g)

theorem exterior_action (X : Mod C A) (Y : Mod C B) :
    ModObj.smul (M := A ⊗ B) (X := ((exterior A B).obj (X,Y)).X) =
      tensorμ A B X.X Y.X ≫
        (ModObj.smul (M := A) (X := X.X) ⊗ₘ ModObj.smul (M := B) (X := Y.X)) :=
  LeftActionModules.Braided.product_action ((fromMod C A).obj X) ((fromMod C B).obj Y)

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [AdmitsMultifusion k C]

/-- The abelian structure on modules uses the original addition of module maps. -/
abbrev modAbelian (hA : IsSeparableAlgebraObject A) : Abelian (Mod C A) :=
  letI := Bimod.isFiniteAbelian_leftMod k (R := Mon.mk A) hA
  AdmitsLocallyFinite.toAbelian k (Mod C A)

/-- The category of bundled modules over the braided product is the relative
Deligne product, with precisely the exterior bifunctor on the nose. -/
def relative (hA : IsSeparableAlgebraObject A) (hB : IsSeparableAlgebraObject B) :
    letI := modAbelian k hA
    letI := modAbelian k hB
    letI := modAbelian k (hA.tensor hB)
    letI := leftFromRight C (Mod C B)
    RelativeDeligneTensorProduct (C := C) (M := Mod C A) (N := Mod C B)
      (P := Mod C (A ⊗ B)) k := by
  letI := AdmitsLocallyFinite.toAbelian k C
  letI := AdmitsMultitensor.rigidCategory k C
  letI := modAbelian k hA
  letI := modAbelian k hB
  letI := modAbelian k (hA.tensor hB)
  letI := leftFromRight C (Mod C B)
  letI : (fromModRight A).toFunctor.Linear k := inferInstanceAs ((fromMod C A).Linear k)
  letI : (fromModLeft B).toFunctor.Linear k := inferInstanceAs ((fromMod C B).Linear k)
  exact ((LeftActionModules.Braided.balanced A B k).ofSourceEquivalence
    (fromModRight A) (fromModLeft B)).ofTargetEquivalence (toMod C (A ⊗ B))

theorem relative_tensor (hA : IsSeparableAlgebraObject A) (hB : IsSeparableAlgebraObject B) :
    letI := modAbelian k hA
    letI := modAbelian k hB
    letI := modAbelian k (hA.tensor hB)
    letI := leftFromRight C (Mod C B)
    (relative k hA hB).tensor.obj.toFunctor = exterior A B := rfl

end CatLib.TwoCategory.Suspension
