/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:37:00 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.ModuleClassification

/-! EGNO 7.12.20, with no assumption on the characteristic or on global finiteness of M. -/

open CategoryTheory MonoidalCategory Limits CatLib
open CatLib.FiniteGroupRepresentations CatLib.FiniteGroupRepresentations.ModuleFrame
open scoped MonoidalLeftAction

universe u w
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]

example (ex : IsExactModuleAction (FDRep k G) M)
    (ind : IsIndecomposableModuleCategory k (FDRep k G) M) (nz : ∃ m : M, ¬ IsZero m) :
    ∃ (H : Subgroup G) (ψ : H → H → kˣ),
      IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ ∧ ψ 1 1 = 1 ∧
      ∃ E : ModuleEquivalence (FDRep k G) M (ProjectiveRep ψ), E.toFunctor.Linear k :=
  exists_projectiveRep_equivalence k G ex ind nz

#print axioms col_tensor
#print axioms col_unit
#print axioms col_natural
#print axioms col_coord
#print axioms sum_coord_col
#print axioms inc_linear
#print axioms component_mem
#print axioms degree_independent
#print axioms degree_spans
#print axioms col_covariance
#print axioms exists_basis
#print axioms exists_projectiveRep_equivalence
