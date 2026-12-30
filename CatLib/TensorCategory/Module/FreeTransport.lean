/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:52:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.RightModuleTransport
public import CatLib.TensorCategory.Module.FiniteModules

/-! # Transport of free right modules without abelian hypotheses -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D)

section
variable [F.Monoidal] (A : C) [MonObj A]

def mapFreeIso (X : C) :
    (rightModuleMonad (F.obj A)).free.obj (F.obj X) ≅
      (mapAlgebra F A).obj ((rightModuleMonad A).free.obj X) :=
  Monad.Algebra.isoMk (μIso F X A) (by
    change μ F X A ▷ F.obj A ≫ μ F (X ⊗ A) A ≫
        F.map ((α_ X A A).hom ≫ X ◁ MonObj.mul) =
      ((α_ (F.obj X) (F.obj A) (F.obj A)).hom ≫ F.obj X ◁ (μ F A A ≫ F.map MonObj.mul)) ≫
        μ F X A
    rw [F.map_comp,Functor.LaxMonoidal.associativity_assoc,whiskerLeft_comp,
      assoc,assoc,μ_natural_right])

end

variable [F.LaxMonoidal] (A : C) [MonObj A]
variable [Preadditive C] [Preadditive D] [MonoidalPreadditive C] [MonoidalPreadditive D]

@[instance] theorem map_additive [F.Additive] : (mapAlgebra F A).Additive where
  map_add {_ _} f g := Monad.Algebra.Hom.ext (F.map_add (f := f.f) (g := g.f))

@[instance] theorem map_linear (k : Type*) [Field k] [Linear k C] [Linear k D]
    [MonoidalLinear k C] [MonoidalLinear k D] [F.Linear k] : (mapAlgebra F A).Linear k where
  map_smul f r := Monad.Algebra.Hom.ext (F.map_smul r f.f)

end CatLib.RightModules
