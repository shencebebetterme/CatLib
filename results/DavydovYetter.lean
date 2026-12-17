/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:38:35 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.FusionCategory.Rigidity.ThirdVanishing
public import CatLib.FusionCategory.Rigidity.SecondVanishing

/-! # Davydov–Yetter cochains, deformations and rigidity -/

open CatLib CatLib.DavydovYetter

-- Multilinear families are natural in each argument. The two outer faces
-- use coefficient crossings and the internal faces multiply adjacent inputs.
#check Multilinear.cochains
#check Multilinear.differential
#check Multilinear.differential_sq
#check Multilinear.complex
#check Multilinear.d_apply

-- Evaluating the relative coinduced unit identifies the relative Ext
-- resolution with the conventional complex, including its differential.
#check coefficientEquiv
#check centralCoefficientEquiv
#check Multilinear.expandEquiv
#check Multilinear.comparison_d
#check Multilinear.comparisonIso
#check Multilinear.cohomologyEquiv
#check Multilinear.ocneanu

-- Tensorator variations over k[ε]/(ε²) modulo monoidal gauge give H²(F).
#check TwoCochain
#check H2
#check TensorDeformation
#check TensorDeformation.cocycleEquiv
#check TensorDeformation.intertwines_iff
#check TensorDeformation.classEquiv
#check twoCocycle_exact
#check subsingleton_H2
#check tensor_infinitesimal_rigidity
#check tensor_formal_rigidity

-- The first variation of the pentagon is d₃. Trivializations are built
-- from a primitive of the closed variation, successively in each order.
#check AssociatorCochain
#check H3
#check AssociatorDeformation
#check AssociatorDeformation.variation_closed
#check AssociatorDeformation.intertwines_iff
#check AssociatorDeformation.classEquiv
#check d₂_threeCocyclePrimitive
#check subsingleton_H3
#check AssociatorDeformation.rigidity
#check FormalAssociator.rigidity
