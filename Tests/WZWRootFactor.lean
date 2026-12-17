/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:17:36 +08:00
-/
import CatLib.Modular.WZW.RootFactor
open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open scoped TensorProduct
noncomputable section

variable (t : DynkinType) (k : ℕ) (i : Fin t.rank) (X Y : t.WeightModules k)

example : X.obj.tensorAction Y.obj (t.rootFactor k i) = (X.simpleRootFactor Y i).toLinearMap :=
  t.rootFactor_action k i X Y

example (s : Half) (z : X.obj.V ⊗[ℂ] Y.obj.V) :
    X.simpleRootFactor Y i
        ((FiniteModuleRep.tensor X.obj Y.obj).ρ (dp (t.quantumDatum k) s i 1) z) =
      X.obj.tensorAction Y.obj (t.twistedCoproduct k i s) (X.simpleRootFactor Y i z) :=
  t.simpleRootFactor_intertwines k i X Y s z

#print axioms RootFactor.partialSum_raising
#print axioms RootFactor.partialSum_lowering
#print axioms DynkinType.simpleRootFactor_intertwines
