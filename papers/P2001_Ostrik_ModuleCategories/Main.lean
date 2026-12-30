/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.FusionCategory.SimpleModuleGenerator
public import CatLib.Models.SlTwo.QuantumModuleProducts

/-! # Module categories, weak Hopf algebras and modular invariants

Viktor Ostrik (2001). [Source](https://arxiv.org/abs/math/0111139v1)

Realize indecomposable semisimple module categories by connected separable algebras in the fusion case.

[Paper 14 · scope and proofs](../../docs/papers/Morita.md#p14)
-/

open CatLib

-- Theorem 1. Internal Hom out of a simple gives the equivalence
-- `m ↦ [i,m]` to modules for the connected separable algebra `[i,i]`.
#check ModuleInternalHom.reconstructionFromSimple
#check ModuleInternalHom.indecomposable_iff_connected_presentation

-- Application to complex SU(2) at positive level k. Every nonzero indecomposable
-- finite semisimple module category has a right module model. The spin-½ graph,
-- up to unrooted isomorphism, ranges over ADE diagrams of Coxeter number k+2.
-- The rank determines the class independently of the choice of model.
#check SlTwo.SU2.module_model
#check SlTwo.SU2.module_realization_iff
#check SlTwo.SU2.module_equiv_iff_graph_iso
#check SlTwo.SU2.moduleClassesEquiv
#check SlTwo.SU2.moduleClassOf_eq_iff

-- The principal divided-power quotient uses the projected standard module.
-- Its indecomposability criterion also accepts arbitrary product factors.
#check nonzero_indecomposable_iff_simpleSupport
#check QuantumSL2.Weyl.Principal.ade_moduleGraph_of_products
#check QuantumSL2.Weyl.Principal.module_equiv_iff_standard
#check QuantumSL2.Weyl.Principal.module_equiv_iff_graph_iso
#check QuantumSL2.Weyl.Principal.module_realization_products
#check QuantumSL2.Weyl.Principal.exceptional_module_exists_unique
