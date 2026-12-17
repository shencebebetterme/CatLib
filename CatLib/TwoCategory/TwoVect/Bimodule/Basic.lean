/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:11:00 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Module.Basic
public import CatLib.TwoCategory.TwoVect.Algebra.Basic
public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory
public import CatLib.CategoryTheory.Monoidal.ActionEquiv

/-! # Right modules and bimodules in 2Vect

A right action is a 1-cell `M ⊠ B ⟶ M` with coherent unit and product
comparisons on pure tensors. For a bimodule the interchange makes each
right translation a left module functor, respecting both constraints
of the right action. This is the commuting-actions description of EGNO
§7.1. The regular bimodule of a 2Vect algebra uses its multiplication
1-cell on both sides.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {A B M : TwoVect.{u,u+1} k}

/-- The endofunctor indexed by `b` acts as `m ↦ R(m ⊠ b)`. -/
def restrictRightAction (R : tensor M B ⟶ M) : B ⥤ M ⥤ M :=
  (Functor.curry.obj (onPairs R).obj).flip

/-- A right module structure on a fixed 2-vector space `M`. The monoidal
functor supplies `(m · b) · c ≅ m · (b ⊗ c)` and `m ≅ m · 𝟙`. -/
structure InternalRightAction (B M : TwoVect.{u,u+1} k) [MonoidalCategory B.carrier] where
  act : tensor M B ⟶ M
  [coherence : (restrictRightAction act).Monoidal]

namespace InternalRightAction
variable [MonoidalCategory B.carrier] (R : InternalRightAction B M)

/-- Evaluation on pure tensors gives an ordinary right action. -/
@[instance_reducible] def action : MonoidalRightAction B.carrier M.carrier :=
  letI := R.coherence
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (restrictRightAction R.act)

theorem action_obj (m : M) (b : B) :
    letI := R.action
    m ⊙ᵣ b = R.act.obj.obj ((deligne M B).tensor.obj.obj (m,b)) := rfl

omit [IsAlgClosed k] in
private theorem bilinear_aux {D X : Type*} [Category* D] [Category* X]
    [Abelian D] [Abelian X] [Linear k D] [Linear k X] [MonoidalCategory D]
    (F : RightExactBilinearFunctor k X D X) [(Functor.curry.obj F.obj).flip.Monoidal] :
    letI := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (Functor.curry.obj F.obj).flip
    rightExactBilinear k X D X (BalancedBifunctor.regularTensor D X).toFunctor := by
  let := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (Functor.curry.obj F.obj).flip
  exact RelativeDeligneTensorProduct.rightExact_regularTensor k D X
    (fun b => F.property.1 b) (fun m => F.property.2 m)

/-- The canonical balanced functor against the regular left module is
bilinear by restriction of the action 1-cell along the Deligne product. -/
theorem bilinear :
    letI := R.action
    rightExactBilinear k M B M (BalancedBifunctor.regularTensor B.carrier M.carrier).toFunctor := by
  let : (Functor.curry.obj (onPairs R.act).obj).flip.Monoidal := R.coherence
  exact bilinear_aux (onPairs R.act)

end InternalRightAction

/-- A right module object including its underlying 2-vector space. -/
structure InternalRightModule (B : TwoVect.{u,u+1} k) [MonoidalCategory B.carrier] where
  space : TwoVect.{u,u+1} k
  right : InternalRightAction B space

/-- An internal bimodule consists of two action 1-cells on the same
2-vector space with coherent interchange on pure tensors. -/
structure InternalBimodule (A B : TwoVect.{u,u+1} k)
    [MonoidalCategory A.carrier] [MonoidalCategory B.carrier] where
  left : InternalModule A
  right : InternalRightAction B left.space
  interchange :
    letI := left.action
    letI := right.action
    BimoduleCategory A.carrier B.carrier left.space.carrier

namespace InternalBimodule
variable [MonoidalCategory A.carrier] [MonoidalCategory B.carrier]
    (P : InternalBimodule A B)

/-- Forget the left action. -/
def toRightModule : InternalRightModule B := ⟨P.left.space, P.right⟩

/-- The underlying 2-vector space with both actions available by typeclass inference. -/
def space : TwoVect.{u,u+1} k := P.left.space

instance leftAction : MonoidalLeftAction A.carrier P.space.carrier := P.left.action
instance rightAction : MonoidalRightAction B.carrier P.space.carrier := P.right.action
instance bimodule : BimoduleCategory A.carrier B.carrier P.space.carrier := P.interchange

/-- The commuting-actions constraint `a · (m · b) ≅ (a · m) · b`. -/
def crossing (a : A) (m : P.space) (b : B) :
    a ⊙ₗ (m ⊙ᵣ b) ≅ (a ⊙ₗ m) ⊙ᵣ b :=
  Functor.LeftLinear.μₗIso (MonoidalRightAction.actionRight P.space.carrier b) a m

end InternalBimodule

end CatLib.TwoCategory.TwoVect
