/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:45:28 +08:00
-/
module

import CatLib.Classification.RankFive.Izumi.Recovery
import CatLib.TensorCategory.Equivariantization.InvolutionEquivalence
import CatLib.Models.IzumiXu.Equivariantization

/-! # Both comparison directions for the inversion action -/

open CategoryTheory CatLib CatLib.TensorCategory CatLib.CyclicTwo CatLib.CategoricalGroupAction
open scoped CatLib.IzumiXu.Reflection
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction Two D] [TensorGroupAction ℂ Two D]

/-- No labelling or dimension hypothesis on the other realization. -/
example (t : IsTensorEquivalent ℂ (EquivariantObject Two D) IzumiXu.Reflection.Fixed) :
    IsTensorEquivalent ℂ D (IzumiXu.Category .six) :=
  RankFive.Izumi.recover_equivalence IzumiXu.Reflection.catalog t

/-- The single generator suffices, even for a non-strict action. -/
example {e : Fin 4 ≃ SimpleClass D}
    (r : categoryTable ℂ e = RankFour.Model.nearGroupC3Six.table)
    (E : D ≌ IzumiXu.Category .six) [E.functor.Monoidal] [E.functor.Linear ℂ]
    (h : MonoidallyIsomorphic (E.functor ⋙ act _ flip) (act _ flip ⋙ E.functor)) :
    IsTensorEquivalent ℂ (EquivariantObject Two D) IzumiXu.Reflection.Fixed := by
  let := SimpleClass.fintype ℂ D
  let := RankFive.Izumi.near_group_support.universal_trivial r
  exact tensor_equivalent_of_flip E h

/-- The half-braiding on the order-two object recovers the entire
action along with the underlying near-group category. -/
example :
    IsTensorEquivalent ℂ (EquivariantObject Two D) IzumiXu.Reflection.Fixed ↔
      IsEquivariantlyEquivalent ℂ Two D (IzumiXu.Category .six) :=
  RankFive.Izumi.equivariant_iff IzumiXu.Reflection.catalog

/-- No assumption on the fusion table of the comparison target. -/
example :
    IsTensorEquivalent ℂ IzumiXu.Reflection.Fixed (EquivariantObject Two D) ↔
      ∃ (E : IzumiXu.Category .six ≌ D) (_ : E.functor.Monoidal), E.functor.Linear ℂ ∧
        MonoidallyIsomorphic (E.functor ⋙ act D flip) (act _ flip ⋙ E.functor) :=
  RankFive.Izumi.tensor_equivalent_iff_flip IzumiXu.Reflection.catalog

#print axioms CatLib.RankFive.Izumi.equivariant_iff
#print axioms CatLib.RankFive.Izumi.tensor_equivalent_iff_flip
#print axioms CatLib.RankFive.Izumi.recover_equivalence
#print axioms CatLib.CyclicTwo.tensor_equivalent_of_flip
