import CatLib.Modular.WZW.ModularRelation
import CatLib.Modular.WZW.Multiplicity

open CatLib.WZW
open scoped Classical

example (t : DynkinType) (k : ℕ) :
    (t.normalizedS k * t.inverseTwist k) ^ 3 =
      t.anomaly k • (t.charge k).permMatrix ℂ :=
  t.modularRelation k

example : (DynkinType.A 2).verlinde 3 A2Adjoint.adjoint A2Adjoint.adjoint
    A2Adjoint.adjoint = 2 := A2Adjoint.multiplicity

#print axioms DynkinType.modularRelation
#print axioms DynkinType.anomaly_norm
#print axioms A2Adjoint.multiplicity
