/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 19:59:50 +08:00
-/
module

public import CatLib.TwoCategory.HigherAlgebra

/-! # Algebras, bimodules and higher Morita theory -/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Algebras in 2Vect -/

-- Compare strong algebra maps and module objects with their tensor category descriptions.
#check TwoVect.AlgebraObject.Map.homEquivalence
#check TwoVect.Algebra.moduleBiequivalence
#check TwoVect.Algebra.freeOnVect

-- Pass to the enveloping algebra and test separability of multiplication.
#check TwoVect.AlgebraObject.envelopingIso
#check TwoVect.AlgebraObject.separableMultiplication

-- Relative products have a universal property for cells and a regular bimodule unit.
#check TwoVect.RelativeProduct.existsUnique_cell
#check TwoVect.InternalBimodule.productRegular

/-! ## Evaluation on the regular module -/

-- Evaluation is fully faithful on maps between transformations, including the bimodule case.
#check Morita.evaluationFullyFaithful
#check Morita.bimoduleEvaluationFullyFaithful
#check Morita.bimoduleModificationEquiv

/-! ## Ordered monoids -/

-- In the ordered model, relative products give the Watts and Morita biequivalences.
#check Gray.Ordered.relativeIsColimit
#check Gray.Ordered.wattsBiequivalence
#check Gray.Ordered.morita
#check Gray.Ordered.morita_iff
#check Gray.Ordered.RightAction.doubleCentralizer
