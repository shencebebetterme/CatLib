/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Lift
public import CatLib.TensorCategory.Module.ExactCenter
public import Mathlib.CategoryTheory.Adjunction.Unique
public import CatLib.TensorCategory.Center.DimensionModule

/-! # Central induction in the module dual -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Functor MonoidalOpposite DualModuleCategory
attribute [local instance] endofunctorMonoidalCategory

section
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]
local notation "D" => DualModuleCategory C M k

local instance exactLeft (X : C) : PreservesFiniteColimits (actionLeft M X) :=
  (actionLeft_exact X).2
local instance additiveRight (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The adjoint object of the module category, with its canonical half-braiding. -/
def adjoint : Center C := (lift k C M).obj (𝟙_ D)

end

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction (C := C) (M := M) (k := k)

attribute [local instance] exactLeft additiveRight
variable [Nonempty (SimpleClass M)]

omit [FiniteAbelianCategory k M] in
theorem morita : (J).IsEquivalence :=
  centerActionIsEquivalenceOfFaithful k (isFaithfulModuleCategory_of_nonempty k C M)

/-- Theorem 3.14. Under the Morita equivalence the lifted end is central
induction in the dual category. Composition in the dual places the outer
functor first, so the equivalence reverses braidings. -/
def inductionIso {I : D ⥤ Center D} (a : Center.forget D ⊣ I) :
    lift k C M ⋙ J ≅ I := by
  let := morita k C M
  let e := (J).asEquivalence
  let i := (liftAdj k C M).rightAdjointUniq (e.toAdjunction.comp a)
  exact isoWhiskerRight i e.functor ≪≫ Functor.associator _ _ _ ≪≫
    isoWhiskerLeft I e.counitIso ≪≫ I.rightUnitor

def adjointIso {I : D ⥤ Center D} (a : Center.forget D ⊣ I) :
    (J).obj (adjoint k C M) ≅ I.obj (𝟙_ D) := (inductionIso k C M a).app _

end CatLib.ActionEnd
