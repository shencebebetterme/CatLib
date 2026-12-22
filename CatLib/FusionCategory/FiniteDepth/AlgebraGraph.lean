/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:08:30 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.Dimension.PrincipalGraph
public import CatLib.TensorCategory.Module.RegularModuleHom

/-! # Principal graphs from separable algebra objects -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option synthInstance.maxSize 4096
variable (k : Type) [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C] [FusionCategory k C]
  (A : C) [MonObj A]

theorem canonical_regular :
    fusionFPDim k (PrincipalGraph.canonical k C (RightModules.regular A)) = fusionFPDim k A := by
  let := SimpleClass.fintype k C
  let R := RightModules.regular A
  let : (actionRight C R).Additive := Functor.additive_of_preserves_binary_products _
  rw [fusionFPDim_sum_simples,fusionFPDim_sum_simples]
  apply Finset.sum_congr rfl
  intro i _
  rw [(actingHomLinearEquiv k (fusionWitness k (C:=C) R R) i.rep).finrank_eq]
  exact congrArg (fun n : ℕ => (n:ℝ) * fusionFPDim k i.rep)
    (LinearAdjunction.homEquiv k (rightModuleMonad A).adj i.rep R).finrank_eq.symm

/-- The incidence numbers are multiplicities of the free right modules. -/
def incidence (i : SimpleClass C) (j : SimpleClass (RightModules A)) : ℕ :=
  Module.finrank k ((rightModuleMonad A).free.obj i.rep ⟶ j.rep)

variable (sep : IsSeparableAlgebraObject A)
include sep

theorem graph {G : RootedGraph} (g : G.Bipartite (incidence k A)) :
    (fusionFPDim k A : ℂ) = G.index := by
  let := RightModules.finiteAbelian_of_separable k A sep
  let := SimpleClass.fintype k (RightModules A)
  rw [← canonical_regular k A]
  exact PrincipalGraph.index k (C:=C) (RightModules.regular A)
    (RightModules.semisimple_of_fusion k sep) g

theorem small [CharZero k] (lo : 4 < fusionFPDim k A) (hi : fusionFPDim k A ≤ 4 + 10/33) :
    fusionFPDim k A = 3 + 2 * Real.cos (2*Real.pi/7) ∨
    fusionFPDim k A = (5 + Real.sqrt 13)/2 := by
  let := RightModules.finiteAbelian_of_separable k A sep
  let := SimpleClass.fintype k (RightModules A)
  rw [← canonical_regular k A] at lo hi ⊢
  exact PrincipalGraph.small_canonical k (C:=C) (RightModules.regular A)
    (RightModules.semisimple_of_fusion k sep) lo hi

end CatLib.FiniteDepth
