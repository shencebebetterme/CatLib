/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:56:03 +08:00
-/
import CatLib.Modular.WZW.WeightPivotal
import CatLib.Modular.WZW.CartanConjugation

/-! # Integral weight categories at arbitrary rank and level -/

open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CategoryTheory Limits MonoidalCategory
noncomputable section
variable (t : DynkinType) (k : ℕ)

example : TensorCategory ℂ (t.WeightModules k) := t.weightTensorCategory k
example : PivotalStructure (t.WeightModules k) := t.weightPivotal k
example : PreservesFiniteLimits (WeightModule.forget (t.quantumDatum k)) := inferInstance
example : PreservesFiniteColimits (WeightModule.forget (t.quantumDatum k)) := inferInstance

example (X : t.WeightModules k) (f : X ⟶ X) :
    ((t.weightPivotal k).leftTrace f).val = (t.pivotal k).leftTrace f.val :=
  t.weightPivotalTrace_val k f

example (X Y : t.WeightModules k) (i : Fin t.rank) :
    (t.cartanFactor k X.p Y.p).toLinearMap ∘ₗ
      TensorProduct.map (X.obj.ρ (dp (t.quantumDatum k) .pos i (t.rootOrder k i)))
        (LinearMap.id : Module.End ℂ Y.obj.V) =
    TensorProduct.map (X.obj.ρ (dp (t.quantumDatum k) .pos i (t.rootOrder k i)))
        (Y.obj.ρ (t.signedTorus k .pos i ^ t.rootOrder k i)) ∘ₗ
      (t.cartanFactor k X.p Y.p).toLinearMap :=
  t.cartanFactor_conj_left k X Y .pos i _

#print axioms WeightModule.abelian
#print axioms DynkinType.weightTensorCategory
#print axioms DynkinType.weightPivotal
#print axioms DynkinType.weightPivotalDim_eq_qdim
#print axioms DynkinType.cartanFactor_natural
#print axioms DynkinType.cartanFactor_conj_left
#print axioms DynkinType.cartanFactor_conj_right
