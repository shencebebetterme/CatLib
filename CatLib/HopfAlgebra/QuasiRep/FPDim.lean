/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:49:14 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Dual
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.Reconstruction.Quasi.UniquenessDimension

/-! # Frobenius–Perron dimensions of quasi-Hopf modules (EGNO Exercise 5.13.8)

The dimension character comes from the forgetful quasi-fiber functor. The
argument only uses left duals and finitely many isomorphism classes of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiAntipode

open CategoryTheory GrothendieckRing
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
  {Q : QuasiBialgebra k H} (s : QuasiAntipode Q)

include s in
/-- Ordinary vector-space dimension computes FPdim even for a nonbijective
antipode, provided the category has a finite simple spectrum. -/
theorem fpDim_eq_finrank [Fintype (SimpleClass (FiniteModuleRep k H))]
    (X : FiniteModuleRep k H) :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := Q.ringCategory
    (compositionPositiveBasis k).fpDim (of X) = (Module.finrank k X.V : ℝ) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := Q.ringCategory
  let := s.rightRigidCategory
  exact (Q.quasiFiberStructure.finrank_eq_fpDim X).symm

include s in
/-- EGNO 5.13.8. A finite-dimensional algebra supplies the required finite
simple spectrum without any splitting or characteristic assumption. -/
theorem fpDim_eq_finrank_of_finiteDimensional [FiniteDimensional k H]
    (X : FiniteModuleRep k H) :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := Q.ringCategory
    letI := FiniteModuleRep.finiteAbelianOfLarge k H
    letI : Finite (SimpleClass (FiniteModuleRep k H)) :=
      FiniteAbelianCategory.finite_simples (k := k)
    letI := Fintype.ofFinite (SimpleClass (FiniteModuleRep k H))
    (compositionPositiveBasis k).fpDim (of X) = (Module.finrank k X.V : ℝ) := by
  let := FiniteModuleRep.finiteAbelianOfLarge k H
  let : Finite (SimpleClass (FiniteModuleRep k H)) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass (FiniteModuleRep k H))
  exact s.fpDim_eq_finrank X

end CatLib.QuasiAntipode
