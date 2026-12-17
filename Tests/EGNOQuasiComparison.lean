/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:38:59 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Comparison

open CategoryTheory CatLib CatLib.FiberEnd

#check QuasiFiberStructure.normalized
#check QuasiFiberStructure.normalized_isNormalized
#check QuasiFiberStructure.exists_normalized
#check QuasiFiberEquivalent.refl
#check QuasiFiberEquivalent.symm
#check QuasiFiberEquivalent.trans
#check FiberEquivalent.toQuasiFiberEquivalent
#check quasiComparison_associator
#check quasiComparisonMonoidal
#check quasiComparison_ε_hom
#check quasiComparison_μ_hom
#check quasiReconstruction

#check quasiReconstruction_of_quasiFiber

#print axioms QuasiFiberStructure.normalized
#print axioms QuasiFiberStructure.normalized_isNormalized
#print axioms QuasiFiberStructure.exists_normalized
#print axioms QuasiFiberEquivalent.refl
#print axioms QuasiFiberEquivalent.symm
#print axioms QuasiFiberEquivalent.trans
#print axioms FiberEquivalent.toQuasiFiberEquivalent
#print axioms quasiComparison_associator
#print axioms quasiComparisonMonoidal
#print axioms quasiComparison_ε_hom
#print axioms quasiComparison_μ_hom
#print axioms quasiReconstruction
#print axioms quasiReconstruction_of_quasiFiber

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F) (hJ : J.IsNormalized)

example :
    letI := (quasiBialgebra k F J hJ).monoidalCategory
    QuasiFiberEquivalent k F (FiniteModuleRep.forget k (End F)) :=
  quasiReconstruction k F J hJ

example :
    letI := (quasiBialgebra k F J.normalized J.normalized_isNormalized).monoidalCategory
    QuasiFiberEquivalent k F (FiniteModuleRep.forget k (End F)) :=
  quasiReconstruction_of_quasiFiber k F J
