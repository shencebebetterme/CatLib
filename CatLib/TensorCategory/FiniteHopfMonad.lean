/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:10:44 +08:00
-/
module

public import CatLib.TensorCategory.FiniteLift
public import CatLib.CategoryTheory.Monoidal.Bimonad.FusionRigidity
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras

/-! # One fusion operator suffices for a finite right exact bimonad

The forgetful functor creates the tensor product and detects exactness.
The one-sided duals from fusion therefore give all the duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    (T : Monad C) [IsBimonad T] [T.toFunctor.Additive] [T.toFunctor.Linear k]
    [PreservesFiniteColimits T.toFunctor]

@[instance_reducible] def rigidOfRight (h : RightFusionInvertible T) :
    RigidCategory T.Algebra := by
  let := MonadAlgebras.finiteAbelian k T
  let := ((right_unary_iff T).mpr h).some.rigid.some
  let := FiniteLift.right k T.forget
  exact {}

@[instance_reducible] def rigidOfLeft (h : LeftFusionInvertible T) :
    RigidCategory T.Algebra := by
  let := MonadAlgebras.finiteAbelian k T
  let := ((left_unary_iff T).mpr h).some.rigid.some
  let := FiniteLift.left k T.forget
  exact {}

theorem fusion_iff : LeftFusionInvertible T ↔ RightFusionInvertible T := by
  constructor
  · intro h
    let := rigidOfLeft k T h
    exact (right_unary_iff T).mp ((RightAntipode.iff_rigid T).mpr ⟨inferInstance⟩)
  · intro h
    let := rigidOfRight k T h
    exact (left_unary_iff T).mp ((LeftAntipode.iff_rigid T).mpr ⟨inferInstance⟩)

@[instance_reducible] def finiteAlgebras (h : RightFusionInvertible T) :
    FiniteMultitensorCategory k T.Algebra := by
  let := MonadAlgebras.finiteAbelian k T
  let := rigidOfRight k T h
  let := monoidalPreadditive_of_faithful T.forget
  let := MonoidalLinear.ofFaithful k T.forget
  let : IsMultitensorCategory k T.Algebra := {}
  exact FiniteMultitensorCategory.ofExisting k T.Algebra

end CatLib.Bimonad
