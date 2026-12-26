/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adjoints of functors that commute with right actions commute with them, when the acting
category has duals: the case of right actions, through the monoidal opposite.
-/
public import Canon.Lemmas.TensorCat.ActionExact
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section
/-! # Adjoints of right module functors -/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

section Rigid

variable (D)

/-- If every object of `D` has a left dual, every object of the monoidal opposite of `D`
has a right dual: the same object, with the same evaluation and coevaluation. -/
@[instance_reducible]
def rightRigidCategoryMop [LeftRigidCategory D] : RightRigidCategory Dᴹᵒᵖ where
  rightDual X :=
    { rightDual := mop (ᘁ(unmop X))
      exact := exactPairingMop (ᘁ(unmop X)) (unmop X) }

/-- If every object of `D` has a right dual, every object of the monoidal opposite of `D`
has a left dual: the same object, with the same evaluation and coevaluation. -/
@[instance_reducible]
def leftRigidCategoryMop [RightRigidCategory D] : LeftRigidCategory Dᴹᵒᵖ where
  leftDual X :=
    { leftDual := mop ((unmop X)ᘁ)
      exact := exactPairingMop (unmop X) ((unmop X)ᘁ) }

end Rigid

variable {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalRightAction D N]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

section Dictionary

end Dictionary

variable {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

section RightAdjoint

section Lax

variable [F.OplaxRightLinear D]

end Lax

variable [F.RightLinear D] [LeftRigidCategory D]

end RightAdjoint

section LeftAdjoint

section Oplax

variable [G.LaxRightLinear D]

end Oplax

variable [G.RightLinear D] [RightRigidCategory D]

end LeftAdjoint

end TensorCat
