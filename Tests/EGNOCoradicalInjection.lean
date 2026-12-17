/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:05:48 +08:00
-/
import CatLib.HopfAlgebra.CoradicalInjection

/-! EGNO 1.13.8, including the algebraic argument and the unrestricted
coalgebra version using the annihilator description of the first stage. -/

open CatLib Function

example {R S : Type*} [Ring R] [Ring S] [IsArtinianRing S] (f : R →+* S)
    (h : Surjective ((Ideal.Quotient.mk (Ring.jacobson S ^ 2)).comp f)) :
    Surjective f :=
  surjective_of_surjective_mod_jacobson_sq f h

variable {k : Type*} [Field k]

example {R S : Type*} [Ring R] [Ring S] [Algebra k R] [Algebra k S] [FiniteDimensional k S]
    (f : R →ₐ[k] S) (h : Surjective ((Ideal.Quotient.mkₐ k (Ring.jacobson S ^ 2)).comp f)) :
    Surjective f :=
  surjective_of_surjective_mod_jacobson_sq_algHom f h

variable {C D : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup D] [Module k D] [Coalgebra k D]

example (f : C →ₗc[k] D) (h : Set.InjOn f (coalgebraCoradicalFiltration k C 1)) :
    Injective f :=
  injective_of_injOn_coradical_one k f h

example (x : C) : x ∈ coalgebraCoradicalFiltration k C 1 ↔
    ∀ a ∈ (Ring.jacobson (WithConv (C →ₗ[k] k)) ^ 2 : Ideal (WithConv (C →ₗ[k] k))),
      a.ofConv x = 0 :=
  mem_coalgebraCoradicalFiltration k C 1 x

#print axioms CatLib.lift_ideal_power
#print axioms CatLib.surjective_of_surjective_mod_square
#print axioms CatLib.surjective_of_surjective_mod_jacobson_sq
#print axioms CatLib.surjective_of_surjective_mod_jacobson_sq_algHom
#print axioms CatLib.mem_coalgebraCoradicalFiltration
#print axioms CatLib.coalgebraCoradicalFiltration_mono
#print axioms CatLib.Coradical.eval_zero
#print axioms CatLib.Coradical.exists_finite_coordinates
#print axioms CatLib.Coradical.finite_quotient
#print axioms CatLib.Coradical.exists_eval
#print axioms CatLib.Coradical.surjective_on_quotient
#print axioms CatLib.coalgebraCoradicalFiltration_exhaustive
#print axioms CatLib.injective_of_injOn_coradical_one
