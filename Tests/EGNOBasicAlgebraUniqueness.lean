/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:36:35 +08:00
-/
import CatLib.HopfAlgebra.BasicAlgebraUniqueness

open CategoryTheory CatLib
open scoped ModuleCat

universe u v w
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type w} [Category.{v} C] [Abelian C] [Linear k C]
  {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [FiniteDimensional k A] [FiniteDimensional k B]

-- The two presentations already imply that the source is finite.
example (E : C ≌ FGModuleCat.{u} A) (L : C ≌ FGModuleCat.{u} B)
    [E.functor.Linear k] [L.functor.Linear k]
    (ha : IsMulCommutative (A ⧸ Ring.jacobson A))
    (hb : IsMulCommutative (B ⧸ Ring.jacobson B)) : Nonempty (A ≃ₐ[k] B) :=
  basicAlgebra_unique E L ha hb

#print axioms endAlgEquivOfIso
#print axioms endAlgEquivOfPrecomp
#print axioms algebraEquivOfFiberIso
#print axioms finrank_basicPresentation_simple
#print axioms basicAlgebra_unique
