/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:28:29 +08:00
-/
import CatLib.TensorCategory.Module.RelativeMiddleGenerator

open CatLib
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
universe v u w z
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] {P : Type (max v z)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,max v z} (C := C) (M := M) (N := N) (P := P) k)
    {m : M} {n : N} (hm : IsSeparator m) (hn : IsSeparator n)


example [Projective m] [Projective n] :
    Projective (T.tensor.obj.toFunctor.obj (m,n)) := T.projective_tensor m n

example [Projective m] [Projective n] :
    IsSeparator (T.tensor.obj.toFunctor.obj (m,n)) := T.pair_separator hm hn

example [IsAlgClosed k] [Projective m] [Projective n] :
    Projective (T.middle m n) := T.projective_middle m n

#print axioms CatLib.RelativeDeligneTensorProduct.projective_middle
#print axioms CatLib.RelativeDeligneTensorProduct.pair_separator
#print axioms CatLib.RelativeDeligneTensorProduct.middle_rex_detection
