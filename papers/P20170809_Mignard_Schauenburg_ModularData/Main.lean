/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:36:20 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModularDataMultiplicity

/-! # Modular categories are not determined by their modular data

Michaël Mignard and Peter Schauenburg (2017).
[Paper](https://arxiv.org/abs/1708.02796) · [Guide](README.md)
-/

open CatLib CatLib.TwistedDouble CatLib.MignardSchauenburg

-- S and T on projective centralizer characters, on the graded centers
-- and on the actual categories of right modules.
#check LabelDataEquiv.entry
#check LabelDataEquiv.twist
#check LabelDataEquiv.center
#check LabelDataEquiv.rep
#check LabelDataEquiv.dimension
#check LabelDataEquiv.multiplicity

-- Explicit group of order 55 and arbitrary finite families.
#check exists_order55
#check exists_family

-- Consequences for the modular-data map on positive braided classes.
#check not_injective_rank49
#check ModularRankModel.Positive.finite_fiber
#check unbounded_fibers
