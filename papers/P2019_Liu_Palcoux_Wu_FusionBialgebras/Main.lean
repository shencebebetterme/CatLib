/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Obstruction.Schur
public import CatLib.FusionRing.Analysis.Schur

/-! # Fusion bialgebras and Fourier analysis

Zhengwei Liu, Sébastien Palcoux and Jinsong Wu (2019). [Source](https://arxiv.org/abs/1910.12059v5)

Turn a failed dual Schur inequality into an obstruction to unitary ribbon realizations.

[Paper 36 · scope and proofs](../../docs/papers/Fusion.md#p36)
-/

open CatLib

-- Corollary 8.5. A full character family tests dual Schur positivity.
-- Proposition 3.3 applies here to actual unitary ribbon realizations.
#check BasedRingData.dualSchur_iff
#check Categorification.unitary_dualSchur
#check no_unitaryRibbon_categorification
