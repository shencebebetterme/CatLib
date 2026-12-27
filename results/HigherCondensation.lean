/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 19:59:50 +08:00
-/
module

public import CatLib.TwoCategory.HigherCondensation

/-! # Higher anyon condensation and local modules -/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Locality in a Gray monoid -/

-- For local modules, forgetting the holonomy condition gives fully faithful functors on hom categories.
#check Gray.Algebra.LocalModule.forgetFullyFaithful
#check Gray.Algebra.Etale.condense

/-! ## Local modules in 2Vect -/

-- Pass between internal local modules and braided module categories and test finite semisimplicity.
#check TwoVect.AlgebraObject.localBiequivalence
#check TwoVect.LocalModule.finiteSemisimple_iff

-- Loops on the regular module identify the Müger center. Connectedness and nondegeneracy
-- enter the criterion for a biequivalence of underlying bicategories with 2Vect.
#check TwoVect.BraidedModCat.regularLoops
#check TwoVect.BraidedModCat.connected_iff
#check TwoVect.BraidedModCat.modular_iff_loopsVec
#check TwoVect.LocalModule.biequivalence_iff

/-! ## Ordered interfaces -/

-- In the ordered model interfaces admit a coset description.
#check Gray.Ordered.Alg.interfaceCosets

/-! ## Condensation envelopes -/

-- Central functors between premultifusion Gray monoids are localized
-- at biequivalences of the underlying 2-categories.
open CatLib.HigherCategory.MultifusionClassification
#check PreMultifusion.exists_envelope
#check PreMultifusion.IsEnvelope.universal
#check PreMultifusion.IsEnvelope.unique_iso
#check PreMultifusion.IsEnvelope.equivalence
#check PreMultifusion.IsEnvelope.idempotent
