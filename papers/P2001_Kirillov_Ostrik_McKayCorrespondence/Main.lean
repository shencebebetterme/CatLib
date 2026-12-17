/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.LocalModuleModularity
public import CatLib.FusionCategory.Witt.ChargeInvariant

/-! # On a q-analog of the McKay correspondence and the ADE classification of sl₂ conformal field theories

Alexander Kirillov Jr. and Viktor Ostrik (2001). [Source](https://arxiv.org/abs/math/0101219v3)

Construct modular local modules and prove that the branching matrix intertwines twists.

[Paper 19 · scope and proofs](../../docs/papers/Morita.md#p19)
-/

open CatLib

-- Theorems 4.1 and 4.5. A twist-free connected étale algebra gives
-- modular local modules. Their restriction matrix satisfies `T * B = B * T₀`.
#check LocalModules.twist_restriction_matrix
#check LocalModules.modular
#check LocalModules.globalFPDim
#check Witt.charge_local
