/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:49:40 +08:00
-/
import CatLib.CategoryTheory.Abelian.FiniteWattsMonoidal

/-! EGNO 2.5.4 over an arbitrary finite-dimensional, possibly noncommutative algebra. -/

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.FiniteEilenbergWatts
open scoped ModuleCat
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

example :
    letI : IsNoetherianRing A := IsNoetherianRing.of_finite k A
    (monoidalEquivalence k A).IsMonoidal := (finite_eilenbergWatts k A).1

variable [IsNoetherianRing A] (M N : FiniteBimodule k A)

example : PreservesFiniteColimits ((tensorFunctor k A).obj M).obj :=
  ((tensorFunctor k A).obj M).property.1

example : ((tensorFunctor k A).obj M).obj.Linear k := ((tensorFunctor k A).obj M).property.2

example : (tensorFunctor k A).Monoidal := inferInstance
example : (evaluation k A).Monoidal := inferInstance
example : (monoidalEquivalence k A).IsMonoidal := inferInstance

example : (M ⊗ N).V =
    ((tensorFunctor k A).obj M).obj.obj (((tensorFunctor k A).obj N).obj.obj (regular A)) := rfl

example (P : FiniteBimodule k A) (b : N.V →+ (M.V ⟶ P.V))
    (hb : ∀ (a : A) (y : N.V), b (a • y) = (M.action (.op a)).asHom ≫ b y)
    (hr : ∀ (a : Aᵐᵒᵖ) (y : N.V), b ((N.action a).asHom.hom.hom y) = b y ≫ (P.action a).asHom) :
    ∃! g : M ⊗ N ⟶ P, ∀ y, relativePair M N y ≫ g.hom = b y :=
  relativePair_bimodule M N b hb hr

#print axioms CatLib.FiniteEilenbergWatts.finite_eilenbergWatts
#print axioms CatLib.FiniteEilenbergWatts.tensorIncl_universal
#print axioms CatLib.FiniteEilenbergWatts.tensorIncl_map
#print axioms CatLib.FiniteEilenbergWatts.relativePair_balance
#print axioms CatLib.FiniteEilenbergWatts.relativePair_action
#print axioms CatLib.FiniteEilenbergWatts.relativePair_bimodule
#print axioms CatLib.FiniteEilenbergWatts.relativePair_tensorHom
