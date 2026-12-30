/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:51:56 +08:00
-/
module

public import CatLib.FusionCategory.Morita.InvertibleClasses
public import CatLib.TensorCategory.Module.RestrictedBimodule
public import CatLib.TensorCategory.Module.FiniteBimoduleCategory
public import CatLib.CategoryTheory.Semisimple.Projective

/-! # Restriction of finite semisimple bimodule categories

Restricting the left action along a linear tensor functor keeps the
underlying category and its right action. In particular the target of
a tensor functor is a bimodule category for the source and target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
universe u v

variable (k : Type*) [Field k]

attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor

/-- Right multiplication is a linear left action of the reversed tensor category. -/
theorem regularRightLinearModuleCategory (D : Type*) [Category* D] [FiniteMultitensorCategory k D] :
    LinearModuleCategory Dᴹᵒᵖ D k :=
  (FiniteBimoduleCategory.regular k D).rightModule

namespace FiniteSemisimpleBimoduleCategory
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

/-- The restricted action on any finite semisimple bimodule. -/
def restrictLeft (N : FiniteSemisimpleBimoduleCategory.{u,v} k D E) :
    FiniteSemisimpleBimoduleCategory.{u,v} k C E where
  carrier := N.carrier
  semisimple := N.semisimple
  leftAction := RestrictAction.action F N.carrier
  rightAction := N.rightAction
  bimodule := RestrictAction.bimodule F E N.carrier
  leftAt m := rightExactLinear_comp k _ (F := F) (G := actionRight D m)
    ⟨(Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple (k := k)) F).2,
      inferInstance⟩ (N.leftAt m)
  leftBy X := N.leftBy (F.obj X)
  rightAt := N.rightAt
  rightBy := N.rightBy

/-- The regular target with left action restricted along the functor.
Both actions and the interchange reduce to their original definitions. -/
def ofFunctor : FiniteSemisimpleBimoduleCategory k C D :=
  restrictLeft k F (regular k D)

end FiniteSemisimpleBimoduleCategory
end CatLib
