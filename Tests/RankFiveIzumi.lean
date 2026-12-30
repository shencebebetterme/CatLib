/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:09:24 +08:00
-/
module

import CatLib.Classification.RankFive.Izumi.Reduction
import CatLib.Models.IzumiXu.Equivariantization
import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-! # Descent of arbitrary realizations of the equivariantized Izumi–Xu row -/

open CategoryTheory MonoidalCategory CatLib CatLib.RankFive CatLib.CyclicTwo CatLib.CategoricalGroupAction
open CatLib.FusionTable CatLib.TensorCategory

example (P : Realization.{1,0} ℂ (table_laws .izumiEquivariantization)) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D)
      (_ : CategoricalGroupAction Two D) (_ : TensorGroupAction ℂ Two D)
      (f : Fin 4 ≃ SimpleClass D),
      categoryTable ℂ f = RankFour.Model.nearGroupC3Six.table ∧
      (∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) ∧
      IsTensorEquivalent ℂ P.C (EquivariantObject Two D) :=
  Izumi.tensor_reduction P.table_eq

open scoped CatLib.IzumiXu.Reflection

example : ∃ z : SimpleClass (Center IzumiXu.Reflection.Fixed),
    Nonempty (z.rep.1 ≅ (IzumiXu.Reflection.numbering 1).rep) ∧
    Nonempty (z.rep ⊗ z.rep ≅ 𝟙_ (Center IzumiXu.Reflection.Fixed)) ∧
    (β_ z.rep z.rep).hom = 𝟙 _ :=
  Izumi.central_involution IzumiXu.Reflection.catalog
