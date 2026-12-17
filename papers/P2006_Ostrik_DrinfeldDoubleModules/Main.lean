/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation
public import CatLib.FusionCategory.Pointed.ModuleCosets
public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.FusionCategory.Pointed.SubgroupModules

/-! # Module categories over the Drinfeld double of a finite group

Viktor Ostrik (2006). [Source](https://arxiv.org/abs/math/0202130v2)

Present indecomposable semisimple module categories over twisted graded spaces by a subgroup and cochain.

[Paper 58 · scope and proofs](../../docs/papers/Symmetry.md#p58)
-/

open CatLib

-- Example 2.1 and §3. A stabilizer and its cochain give the subgroup
-- algebra. The corresponding dual is a category of internal bimodules.
#check TwistedGradedVec.exists_twistedSubgroupModuleEquivalence
#check GradedVec.SubgroupAlgebra.semisimple_indecomposable
#check TwistedGradedVec.cosetSimpleEquiv
#check IsGroupTheoreticalFusion.exists_bimodulePresentation
