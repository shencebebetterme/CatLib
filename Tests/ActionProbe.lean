/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:35:41 +08:00
-/
import CatLib.TensorCategory.Module.ActionProbe

open CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u
variable {k : Type*} [Field k] {A B : Type*} [Category.{v} A] [Category.{v} B]
    [Abelian A] [Abelian B] [Linear k A] [Linear k B]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [LocallyFinite k M]

example (R : RightExactBilinearFunctor k A B M)
    {a : A} {b : B} [Projective a] [Projective b] [Projective (R.obj.obj (a,b))]
    (p : GeneratesByFiniteSums a) (q : GeneratesByFiniteSums b) :
    ∃ (W : RightExactLinearFunctor k M M) (e : R.obj ⟶ R.obj ⋙ W.obj),
      IsRightExactProbe.{v,u} R.obj W e :=
  R.exists_probe p q

example {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [MonoidalLeftAction C M] (m : M)
    (hM : ∀ c : C, rightExactLinear k M M (actionLeft M c))
    (W : RightExactLinearFunctor k M M) (e : actionRight C m ⟶ actionRight C m ⋙ W.obj)
    (h : IsRightExactProbe.{v,u} (actionRight C m) W e) :
    ∃ (_ : W.obj.LeftLinear C) (f : m ⟶ W.obj.obj m),
      ∀ c, e.app c = c ⊴ₗ f ≫ μₗ W.obj c m :=
  h.exists_leftLinear hM

#print axioms CatLib.RightExactBilinearFunctor.exists_probe
#print axioms CatLib.IsRightExactProbe.exists_leftLinear
