/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:43:11 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.Gauge

/-! EGNO 5.12.7. Restriction changes the tensor comparison by the prescribed twist. -/

open CategoryTheory MonoidalCategory CatLib CatLib.FiniteModuleRep
open scoped TensorProduct

universe u v w
variable {k : Type u} {A : Type v} {B : Type w} [Field k]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {Q : QuasiBialgebra k A} {R : QuasiBialgebra k B}

example (E : Q.GaugeEquiv R) :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    QuasiFiberEquivalent k (forget k B) (forget k A) :=
  E.quasiFiberEquivalent

example (E : Q.GaugeEquiv R) (X Y : FiniteModuleRep k B) (x : X.V) (y : Y.V) :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    letI := E.restrictMonoidal
    (Functor.LaxMonoidal.μ (restrict k E.e.toAlgHom) X Y).hom.hom (x ⊗ₜ[k] y) =
      TensorProduct.map (X.eval x) (Y.eval y) E.twist.J.val :=
  X.tensorAction_apply_tmul Y _ x y

#print axioms CatLib.QuasiBialgebra.GaugeEquiv.restrictUnitIso
#print axioms CatLib.QuasiBialgebra.GaugeEquiv.restrictTensorIso
#print axioms CatLib.QuasiBialgebra.GaugeEquiv.tensorator_comm
#print axioms CatLib.QuasiBialgebra.GaugeEquiv.tensorator_associativity
#print axioms CatLib.QuasiBialgebra.GaugeEquiv.restrictMonoidal
#print axioms CatLib.QuasiBialgebra.GaugeEquiv.quasiFiberEquivalent
