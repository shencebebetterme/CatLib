/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:52:56 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Classes
public import CatLib.TensorCategory.RelativeSequence.SliceAlgebra

/-! # The algebra of a marked extension -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {A C M : Type*} {N : Type (v+1)}
    [Category.{v} A] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]

open ExteriorRight FiniteTensorCategory

namespace Extension
variable [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    {T : DeligneTensorProduct.{v,v+1} k C M N} (X : Extension A T)
    {m : M} {H : A} (t : ModuleInternalHom A m m H)

/-- Algebra realization of the induced module in Theorem 3.6.
The marking and action are the ones in the given extension. -/
theorem modules (ex : IsExactModuleAction A M) (ind : IsIndecomposableModuleCategory k A M)
    (nz : ¬ IsZero m) :
    letI := rightAction T
    letI := RestrictAction.action X.quotient N
    Nonempty (ModuleEquivalence X.middle N
      (RightModules (X.inclusion.mapMon.obj (ModuleInternalHom.endAlgebra t)).X)) := by
  let := rightAction T
  let := additive T
  let := ExteriorRight.linear T
  let := X.linear
  let := RestrictAction.action X.quotient N
  let := RestrictAction.linear_of_endofunctors X.quotient
  have e := (canonical T X.inclusion X.quotient X.marking).2.extends_action
  exact slice_modules X.inclusion T X.marking t e X.exact (ind.transitive k ex) nz

end Extension
end CatLib.RelativeSequence
