/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:18:13 +08:00
-/
import CatLib.Modular.WZW.LongestA1

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
open scoped TensorProduct
noncomputable section

example (k : ℕ) (X Y : (DynkinType.A 1).TypeOneModules k) : X ⊗ Y ≅ Y ⊗ X :=
  (DynkinType.longestAction_A1 k).crossing X Y

example (k : ℕ) (a b : Weight .E₈ k) :
    (a.alcoveModule.obj.V ⊗[ℂ] b.alcoveModule.obj.V) ≃ₗ[ℂ]
      (b.alcoveModule.obj.V ⊗[ℂ] a.alcoveModule.obj.V) :=
  DynkinType.longestSwap a.alcoveModule_integral b.alcoveModule_integral

#print axioms QuantumGroup.Lusztig.WeightModule.Weyl.Opposes.factors_dp
#print axioms DynkinType.longestSwap_highest
#print axioms DynkinType.LongestAction.crossing
#print axioms DynkinType.longestCrossing_A1
