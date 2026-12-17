/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:15:17 +08:00
-/
import CatLib.HopfAlgebra.PointedUniqueness

open CategoryTheory CatLib
open scoped ModuleCat

universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

-- Neither coalgebra need be finite-dimensional and the field is arbitrary.
example (ha : IsPointedCoalgebra k A) (hb : IsPointedCoalgebra k B)
    (E : FiniteRightComodule k A ≌ FiniteRightComodule k B) [E.functor.Linear k] :
    Nonempty (A ≃ₗc[k] B) :=
  pointedCoalgebra_unique ha hb E

example {C : Type*} [Category* C] [Abelian C] [Linear k C]
    (ha : IsPointedCoalgebra k A) (hb : IsPointedCoalgebra k B)
    (E : C ≌ FiniteRightComodule k A) (L : C ≌ FiniteRightComodule k B)
    [E.functor.Linear k] [L.functor.Linear k] : Nonempty (A ≃ₗc[k] B) :=
  pointedCoalgebra_unique_of_presentations ha hb E L

#print axioms MatrixCoefficient.mixedCoeff_vanish
#print axioms MatrixCoefficient.mixedTransformation
#print axioms MatrixCoefficient.simpleCoefficients_independent
#print axioms MatrixCoefficient.simpleLine_unique
#print axioms IsPointedCoalgebra.finrank_forget_simple
#print axioms pointedCoalgebra_unique
#print axioms pointedCoalgebra_unique_of_presentations
