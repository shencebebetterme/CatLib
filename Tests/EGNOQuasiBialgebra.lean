/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:34:08 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Bialgebra

/-! EGNO 5.12.4 for a normalized quasi-fiber structure, with no monoidal
structure assumed on the functor. -/

open CatLib CategoryTheory
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
  (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F) (hJ : J.IsNormalized)

noncomputable example : QuasiBialgebra k (End F) := FiberEnd.quasiBialgebra k F J hJ
example : (FiberEnd.quasiBialgebra k F J hJ).delta = FiberEnd.quasiComul k F J := rfl
example : (FiberEnd.quasiBialgebra k F J hJ).associator = FiberEnd.quasiAssociator k F J := rfl
include J in
example : FiniteDimensional k (End F) := FiberEnd.quasiEnd_finiteDimensional k F J

#print axioms FiberEnd.quad_ext
#print axioms FiberEnd.quadApp_deltaFirst
#print axioms FiberEnd.quadApp_deltaMiddle
#print axioms FiberEnd.quadApp_deltaLast
#print axioms FiberEnd.quadApp_append
#print axioms FiberEnd.quasiAssociator_pentagon
#print axioms FiberEnd.quasiBialgebra
#print axioms FiberEnd.quasiEnd_finiteDimensional
