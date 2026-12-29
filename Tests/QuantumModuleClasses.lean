/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:54:14 +08:00
-/
module

import CatLib.Models.SlTwo.QuantumModuleClasses

/-! # ADE classification for the tilting quotient at the SU(2) phase -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory CatLib.QuantumSL2 CatLib.QuantumSL2.Weyl
open scoped MonoidalLeftAction CatLib.QuantumSL2.Weyl.Principal
set_option backward.isDefEq.respectTransparency false

variable (ℓ : ℕ) [NeZero ℓ]

example : Quotient (SemisimpleModuleModel.moduleSetoid.{1} ℂ (Tilting.Quotient (principal ℓ))) ≃
    {r // SlTwo.SU2.IsModuleRank ℓ r} :=
  Principal.moduleClassesEquiv ℓ

example (G : RootedGraph) :
    (∃ p, G.IsADEAt p (ℓ+2)) ↔
      ∃ (M : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal ℓ)))
        (e : SimpleClass M.carrier ≃ G.V), ∀ i j, G.adj (e i) (e j) =
          Module.finrank ℂ (j.rep ⟶
            (Tilting.project (principal ℓ)).obj (Tilting.standard (principal ℓ)) ⊙ₗ i.rep) :=
  Principal.module_realization_iff ℓ G

private def exceptional (k r n : ℕ) [NeZero k] : Prop :=
  ∃ M : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal k)),
    (∃ (G : RootedGraph.{1}) (e : SimpleClass M.carrier ≃ G.V),
      G.HasThreeArms 1 n ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ Principal.standard k ⊙ₗ i.rep)) ∧
    ∀ N : SemisimpleModuleModel.{1} ℂ (Tilting.Quotient (principal k)),
      Nat.card (SimpleClass N.carrier) = r →
      Nonempty (ModuleEquivalence (Tilting.Quotient (principal k)) N.carrier M.carrier)

example : exceptional 10 6 1 := Principal.exceptional_module_exists_unique 10 6 (by decide)
example : exceptional 16 7 2 := Principal.exceptional_module_exists_unique 16 7 (by decide)
example : exceptional 28 8 3 := Principal.exceptional_module_exists_unique 28 8 (by decide)

#print axioms Principal.module_equiv_iff_graph_iso
#print axioms Principal.module_realization_iff
#print axioms Principal.exceptional_module_exists_unique
