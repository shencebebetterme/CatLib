/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:10:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.FunctorColimit
public import CatLib.TensorCategory.Module.ActionFirstRightExact
public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Module.DoubleDualAction

/-! # Restricting evaluation along a right exact monoidal functor -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open MonoidalOpposite
variable {k : Type*} [Field k] {B C N : Type*} [Category* B] [Category* C] [Category* N]
    [FiniteTensorCategory k B] [MonoidalCategory C] [RigidCategory C]
    [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    (F : B ⥤ DualModuleCategory C N k) [F.Monoidal] [PreservesFiniteColimits F]

/-- A right exact F stays right exact after evaluation at any module object. -/
theorem orbit_rightExact (n : N) :
    letI := action F N
    PreservesFiniteColimits (actionRight B n) := by
  let := action F N
  let (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2
  let := RightExactModuleFunctor.evaluation_rightExact (C := C) (N := N) k n
  exact inferInstanceAs (PreservesFiniteColimits
    (F ⋙ (unmopEquiv (RightExactModuleFunctor C N N k)).functor ⋙
      RightExactModuleFunctor.evaluation k C N n))

variable [∀ X : C, (actionLeft N X).Additive] [∀ X : C, (actionLeft N X).Linear k]

/-- The evaluation action of a right exact strong monoidal functor into
the dual is exact in both variables by rigidity of the acting category. -/
theorem linear_of_endofunctors [LocallyFinite k N] [F.Linear k] :
    letI := action F N
    LinearModuleCategory B N k := by
  let := action F N
  let (n : N) : PreservesFiniteColimits (actionRight B n) := orbit_rightExact F n
  refine {
    additive_left X := inferInstanceAs (actionLeft N (F.obj X)).Additive
    linear_left X := inferInstanceAs ((actionLeft N (F.obj X)).Linear k)
    linear_right := ?_
    leftExact_right n := actionRight_preservesFiniteLimits k n
    rightExact_right n := orbit_rightExact F n }
  intro n
  constructor
  intro X Y f r
  exact congrArg (fun t => t.unmop.hom.hom.app n) (F.map_smul r f)

end CatLib.RestrictAction
