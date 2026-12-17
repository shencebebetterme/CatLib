/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.ModularFunctor.TorusSurgery

/-! # On generalizations of Verlinde's formula

Peter Bantay (2000). [Source](https://arxiv.org/abs/hep-th/0007164v1)

Express the trace of the torus involution as the sum of squares of second indicators.

[Paper 68 · scope and proofs](../../docs/papers/Topology.md#p68)
-/

open CatLib CatLib.FusionCenter CatLib.ModularFunctor

-- The indicator evaluation below (9) for the elliptic involution.
#check torus_involution_entry
#check torus_involution_trace
