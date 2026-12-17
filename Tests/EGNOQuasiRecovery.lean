/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:42:30 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.Recovery

open CategoryTheory CatLib

#check FiniteModuleRep.endAlgEquivOfLarge
#check FiniteModuleRep.endAlgEquivOfLarge_apply
#check QuasiBialgebra.recover_counit
#check QuasiBialgebra.recover_delta
#check QuasiBialgebra.recover_associator
#check QuasiBialgebra.recover

#print axioms FiniteModuleRep.endAlgEquivOfLarge
#print axioms FiniteModuleRep.endAlgEquivOfLarge_apply
#print axioms QuasiBialgebra.recover_counit
#print axioms QuasiBialgebra.recover_delta
#print axioms QuasiBialgebra.recover_associator
#print axioms QuasiBialgebra.recover

noncomputable section
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] (Q : QuasiBialgebra k H)

example :
    letI := Q.monoidalCategory
    letI := FiniteModuleRep.finiteAbelianOfLarge k H
    Q.GaugeEquiv (FiberEnd.quasiBialgebra k (FiniteModuleRep.forget k H)
      Q.quasiFiberStructure Q.quasiFiberStructure_isNormalized) := Q.recover

example (a : H) (X : FiniteModuleRep k H) (x : X.V) :
    ((Q.recover.e a).asHom.app X).hom x = X.ρ a x :=
  FiniteModuleRep.endAlgEquivOfLarge_apply k H a X x
