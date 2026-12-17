/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:09:07 +08:00
-/
import CatLib.Modular.WZW.HighestFactors
import CatLib.Modular.WZW.AlcoveModule

open CatLib WZW QuantumGroup.Lusztig WeightModule.Weyl
open scoped TensorProduct

example (t : DynkinType) :
    t.wordEval t.longestWord = t.weylEquiv.symm t.longest ∧
    t.IsReducedWord t.longestWord ∧ t.longestWord.length = t.positiveCount :=
  ⟨t.longestWord_eval, t.longestWord_reduced, t.longestWord_length⟩

-- The second entry can have arbitrary weight.
example {t : DynkinType} {k : ℕ} (a b : Weight t k) (y : b.alcoveModule.obj.V) :
    factors a.alcoveModule b.alcoveModule a.alcoveModule_integral b.alcoveModule_integral
      t.longestWord (a.alcoveVector ⊗ₜ[ℂ] y) = a.alcoveVector ⊗ₜ[ℂ] y :=
  a.longestFactors_highest a.alcoveVector_highest a.alcoveModule_integral b.alcoveModule_integral y

#print axioms factors_word
#print axioms factors_eq
#print axioms DynkinType.longestWord_eval
#print axioms DynkinType.longestWord_reduced
#print axioms DynkinType.longestWord_length
#print axioms Weight.rootVector_killed
#print axioms Weight.longestFactors_highest
