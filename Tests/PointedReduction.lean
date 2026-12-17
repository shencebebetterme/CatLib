/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:01:54 +08:00
-/
import CatLib.FusionCategory.GoodReduction.Pointed

/-! # Comparing the actual tensor categories in two fibers -/

open CategoryTheory MonoidalCategory CatLib
universe u
variable {G R L : Type u} [Group G] [Finite G] [CommRing R] [Field L]
    (A : PointedForm R G) (f : R →+* L)

noncomputable example [IsAlgClosed L] : PointedFusionCategory L (A.Fiber f) := inferInstance

noncomputable example (g h : G) : A.line f g ⊗ A.line f h ≅ A.line f (g * h) :=
  A.lineTensor f g h

example {q : ℕ} (hq : q.Prime) [CharP L q] (d : ℕ)
    (h : ∀ a b c, A.associator a b c ^ (q^d) = 1) :
    (A.map f).associator = fun _ _ _ => 1 :=
  A.map_eq_trivial_of_prime_power hq f d h

#print axioms GradedVec.twistedFiniteFreeMonoidal
#print axioms PointedForm.lineTensor
#print axioms PointedForm.compareFibers
#print axioms PointedForm.map_eq_trivial_of_prime_power
#print axioms IsAssociatorCocycle.integral_representative
#print axioms exists_algebraicInteger_reduction
#print axioms PointedFusionCategory.exists_integral_form
#print axioms PointedFusionCategory.good_reduction
