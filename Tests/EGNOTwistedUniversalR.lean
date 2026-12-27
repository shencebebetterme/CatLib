/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:58:14 +08:00
-/
import CatLib.HopfAlgebra.ModuleRep.TwistBraided

open CategoryTheory CatLib
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
variable (q : QuasitriangularStructure k H) {J : (H ⊗[k] H)ˣ} (hJ : IsBialgebraTwist k J)

-- No dimension hypothesis is needed to bundle a universal tensor.
example {R : H ⊗[k] H} (h : Hopf.IsUniversalRMatrix k R) :
    (QuasitriangularStructure.ofUniversalRMatrix h).R.val = R := rfl

example : HasBijectiveAntipode k H := q.universalRMatrix.antipode_bijective

example : QuasitriangularStructure.ofUniversalRMatrix q.universalRMatrix = q :=
  QuasitriangularStructure.ofUniversalRMatrix_universalRMatrix q

noncomputable example :
    letI : HopfAlgebra k (TwistedBy J) := TwistedBy.hopfAlgebra hJ
    QuasitriangularStructure k (TwistedBy J) := q.twist hJ

example :
    letI : HopfAlgebra k (TwistedBy J) := TwistedBy.hopfAlgebra hJ
    (q.twist hJ).IsTriangular ↔ q.IsTriangular :=
  q.twist_isTriangular_iff hJ

noncomputable example :
    letI : HopfAlgebra k (TwistedBy J) := TwistedBy.hopfAlgebra hJ
    letI := ModuleRep.braidedCategory q
    letI := ModuleRep.braidedCategory (q.twist hJ)
    (ModuleRep.retagEquivalence J).functor.Braided :=
  ModuleRep.twistBraided q hJ

noncomputable example : ModuleRep k H ≌ ModuleCat.{u} H := ModuleRep.moduleEquivalence k H

#print axioms CatLib.TwistedBy.antipodeUnit
#print axioms CatLib.TwistedBy.hopfAlgebra
#print axioms CatLib.QuasitriangularStructure.universalRMatrixEquiv
#print axioms CatLib.QuasitriangularStructure.twist
#print axioms CatLib.QuasitriangularStructure.twist_isTriangular_iff
#print axioms CatLib.ModuleRep.braidedCategory
#print axioms CatLib.ModuleRep.twistBraided
#print axioms CatLib.ModuleRep.moduleEquivalence
