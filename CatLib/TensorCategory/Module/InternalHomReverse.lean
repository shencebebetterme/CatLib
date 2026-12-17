/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:47:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomComparison
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # The reverse comparison of internal Homs (EGNO (7.38))

The two functors in (7.38) are left adjoints of the two isomorphic
rank-one functors in (7.37). This proves the reverse comparison without
a faithfulness assumption on the action, even for decomposable categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*}
    [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k

/-- The left adjoint of an orbit evaluated at Z is the left dual of [Z,X]. -/
def orbitLeftAdjointIsoDual {X Z : M} {A : C} (a : ModuleInternalHom C Z X A) :
    (orbitLeftAdjoint (C := C) k X).obj.toFunctor.obj Z ≅ (ᘁA : C) :=
  ((orbitAdjunction (C := C) k X).corepresentableBy Z).uniqueUpToIso
    (ModuleInternalHom.dualCorepresentableBy a)

variable (exactM : IsExactModuleAction C M) [RigidCategory (DualModuleCategory C M k)]

/-- On underlying endofunctors the rank-one comparison identifies the
right adjoints of both sides of (7.38). -/
def rankOneAdjunction {X Y : M} {B : D} (b : ModuleInternalHom D X Y B) :
    actionLeft M B ⊣
      (orbitRightAdjointData k exactM Y).1.obj.toFunctor ⋙ actionRight C X :=
  (actionDualAdjunction M (ᘁB : D) B).ofNatIsoRight
    ((curriedAction D M).mapIso (rankOneIsoDual (orbitRightAdjointData k exactM Y).2 b)).symm

/-- The functorial form of (7.38) before evaluation at Z. -/
def dualOrbitComparison {X Y : M} {B : D} (b : ModuleInternalHom D X Y B) :
    actionLeft M B ≅ (orbitLeftAdjoint (C := C) k X).obj.toFunctor ⋙ actionRight C Y :=
  (rankOneAdjunction k exactM b).leftAdjointUniq
    ((orbitAdjunction (C := C) k X).comp (orbitRightAdjointData k exactM Y).2.adj)

/-- EGNO (7.38), specialized in (7.53) by taking X = Y = Z = 𝟙. -/
def reverseInternalHomComparison {X Y Z : M} {A : C} {B : D}
    (a : ModuleInternalHom C Z X A) (b : ModuleInternalHom D X Y B) :
    B ⊙ₗ Z ≅ (ᘁA : C) ⊙ₗ Y :=
  (dualOrbitComparison k exactM b).app Z ≪≫
    (actionRight C Y).mapIso (orbitLeftAdjointIsoDual k a)

end CatLib.DualModuleCategory
