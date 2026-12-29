/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:06:08 +08:00
-/
import CatLib.TensorCategory.Center.MarkedDualRealization

open CatLib CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open CatLib.RealizesCenterAction Functor.LaxMonoidal

universe v
example {k : Type*} [Field k] [IsAlgClosed k] {C X : Type v} [Category.{v} C] [Category.{v} X]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k X]
    (P : Center C ⥤ Center X) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]
    (hc : IsIndecomposableMultitensorCategory C) (nc : ¬ IsZero (𝟙_ C))
    (hb : ∀ Y Z, μ P Y Z ≫ P.map (β_ Y Z).hom = (β_ (P.obj Z) (P.obj Y)).inv ≫ μ P Z Y) :
    RealizesCenterAction k P := of_indecomposable P hc nc hb

#print axioms CatLib.indecomposable_of_simple_central_unit
#print axioms RealizesCenterAction.of_tensor
#print axioms RealizesCenterAction.descend
#print axioms RealizesCenterAction.symm
#print axioms RealizesCenterAction.of_indecomposable
