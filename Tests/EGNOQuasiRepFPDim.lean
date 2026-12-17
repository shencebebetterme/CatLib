/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:50:43 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.FPDim

/-! EGNO Exercise 5.13.8. No semisimplicity or characteristic assumption. -/

open CategoryTheory CatLib CatLib.GrothendieckRing

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    {Q : QuasiBialgebra k H}

example (s : QuasiAntipode Q) [Fintype (SimpleClass (FiniteModuleRep k H))]
    (X : FiniteModuleRep k H) :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := Q.ringCategory
    (compositionPositiveBasis k).fpDim (of X) = (Module.finrank k X.V : ℝ) :=
  s.fpDim_eq_finrank X

example (h : Q.IsQuasiHopf) [FiniteDimensional k H] (X : FiniteModuleRep k H) :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := Q.ringCategory
    letI := FiniteModuleRep.finiteAbelianOfLarge k H
    letI : Finite (SimpleClass (FiniteModuleRep k H)) := FiniteAbelianCategory.finite_simples (k := k)
    letI := Fintype.ofFinite (SimpleClass (FiniteModuleRep k H))
    (compositionPositiveBasis k).fpDim (of X) = (Module.finrank k X.V : ℝ) :=
  h.choose.fpDim_eq_finrank_of_finiteDimensional X

#print axioms CatLib.QuasiAntipode.fpDim_eq_finrank
#print axioms CatLib.QuasiAntipode.fpDim_eq_finrank_of_finiteDimensional
