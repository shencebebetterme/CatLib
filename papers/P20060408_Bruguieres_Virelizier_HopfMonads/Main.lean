/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:56:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad

/-! # Hopf monads

Alain Bruguières and Alexis Virelizier,
[arXiv:math/0604180v2](https://arxiv.org/abs/math/0604180v2).
-/

open CatLib CatLib.Bimonad CatLib.MonadAlgebras

-- Section 2. Tensor structure on the category of algebras.
#check IsBimonad
#check Bimonad.tensor
#check monoidal
#check forgetMonoidal
#check freeOplax
#check adjMonoidal

-- Section 3. The paper's left dual is Mathlib's right dual.
#check LeftAntipode
#check RightAntipode
#check Compatible.left_unique
#check Compatible.right_unique
#check Compatible.first
#check Compatible.second
#check Compatible.lift
#check Compatible.right_iff
#check Compatible.left_iff
#check Compatible.right_natural
#check Compatible.left_natural

-- Theorem 3.7, equations (24) to (31).
#check LeftAntipode.mul
#check LeftAntipode.unit
#check LeftAntipode.tensor
#check LeftAntipode.counit
#check RightAntipode.mul
#check RightAntipode.unit
#check RightAntipode.tensor
#check RightAntipode.counit

-- Theorem 3.8. The action formula, recovery, uniqueness and existence.
#check LeftAntipode.action
#check LeftAntipode.compatible
#check LeftAntipode.recover
#check LeftAntipode.instSubsingleton
#check LeftAntipode.iff_free
#check LeftAntipode.iff_rigid
#check RightAntipode.action
#check RightAntipode.compatible
#check RightAntipode.recover
#check RightAntipode.instSubsingleton
#check RightAntipode.iff_free
#check RightAntipode.iff_rigid
#check hopf_iff

-- Theorems 4.5 and 4.6.
#check rightOperator_iso
#check leftOperator_iso
#check projection_iso
#check projection_delta
#check RightModule
#check RightModule.Hom
#check RightModule.free
#check RightModule.Coinvariants
#check RightModule.Coinvariants.Preserved
#check RightModule.hasPreserved
#check RightModule.induce_f
#check RightModule.exists_descent
#check RightModule.decomposition
#check RightModule.decompositionIso
#check RightModule.essSurj
#check RightModule.equivalence_iff
#check RightModule.fundamental

-- Propositions 6.1, 6.3 and Maschke's theorem 6.5.
#check semisimple_iff_retract
#check semisimple_iff_split
#check separable_iff
#check separable_iff_element
#check NormalizedCointegral
#check cointegral_iff
#check cointegralSection
#check maschke

-- Theorem 9.1 and Remarks 9.2–9.3.
#check ofAdjunction
#check comparisonMonoidal
#check comparison_forget_μ
#check comparison_forget_ε
#check comparison_free_δ
#check comparison_free_η
#check left_of_adjunction
#check right_of_adjunction
#check hopf_of_adjunction
#check canonical
