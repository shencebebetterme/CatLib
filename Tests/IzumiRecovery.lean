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
  have d : RankFour.Model.nearGroupC3Six.table.DiagonalSupport := by
    unfold FusionTable.DiagonalSupport
    decide +kernel
  let := d.universal_trivial r
  exact tensor_equivalent_of_flip E h

#print axioms CatLib.RankFive.Izumi.recover_equivalence
#print axioms CatLib.CyclicTwo.tensor_equivalent_of_flip
