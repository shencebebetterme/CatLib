/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:08:17 +08:00
-/
module

import CatLib.Models.SlTwo.QuantumModuleProducts

/-! # Product decompositions and the ADE classification -/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits CatLib
open CatLib.QuantumSL2 Weyl Weyl.Principal
open scoped MonoidalLeftAction CatLib.ModuleDirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe u v w

section
variable {ℓ : ℕ} [NeZero ℓ]
local notation "Q" => Tilting.Quotient (principal ℓ)

/-- The product criterion with no abelian hypotheses on the factors
gives the ADE theorem in arbitrary object and morphism universes. -/
example {M : Type u} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction Q M] [LinearModuleCategory Q M ℂ] [FiniteAbelianCategory ℂ M]
    (s : ∀ m : M, IsFiniteSemisimple m) (nz : ¬ ∀ m : M, IsZero m)
    (p : ∀ (A B : Type u) [Category.{v} A] [Category.{v} B]
      [MonoidalLeftAction Q A] [MonoidalLeftAction Q B]
      (F : M ⥤ A × B) [F.IsEquivalence] [F.LeftLinear Q],
        (∀ a : A, IsZero a) ∨ (∀ b : B, IsZero b)) :
    ∃ (G : RootedGraph.{0}) (e : SimpleClass M ≃ G.V), (∃ q, G.IsADEAt q (ℓ+2)) ∧
      ∀ i j, G.adj (e i) (e j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep) := by
  have ex : IsExactModuleAction Q M := fun _ _ _ => projective_of_semisimple s _
  exact ade_moduleGraph_of_products s nz ((isIndecomposableModuleCategory_iff_products ℂ ex).mpr p)

example (G : RootedGraph.{w}) (shape : ∃ q, G.IsADEAt q (ℓ+2)) :
    ∃ (M : SemisimpleModuleModel.{1} ℂ Q) (e : SimpleClass M.carrier ≃ G.V),
      FiniteAbelianCategory ℂ M.carrier ∧ IsIndecomposableModuleCategory ℂ Q M.carrier ∧
        ∀ i j, G.adj (e i) (e j) = Module.finrank ℂ (j.rep ⟶ standard ℓ ⊙ₗ i.rep) := by
  obtain ⟨M,e,w,_,h⟩ := module_realization_products G shape
  have ex : IsExactModuleAction Q M.carrier :=
    fun _ _ _ => projective_of_semisimple M.semisimple _
  exact ⟨M,e,M.finiteAbelian,(isIndecomposableModuleCategory_iff_products ℂ ex).mpr h,w⟩

end

#print axioms CatLib.isIndecomposableModuleCategory_iff_reachable
#print axioms CatLib.isIndecomposableModuleCategory_iff_products
#print axioms CatLib.isIndecomposableModuleCategory_iff_simpleSupport
#print axioms CatLib.nonzero_indecomposable_iff_simpleSupport
#print axioms CatLib.QuantumSL2.Weyl.Principal.ade_moduleGraph_of_products
#print axioms CatLib.QuantumSL2.Weyl.Principal.module_equiv_iff_graph_iso_of_products
#print axioms CatLib.QuantumSL2.Weyl.Principal.module_realization_products
