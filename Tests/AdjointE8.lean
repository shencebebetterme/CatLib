/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:31:39 +08:00
-/
module

import CatLib.Models.RankFour.AdjointE8
import CatLib.Classification.RankFour.Braiding.Exceptional

/-! # The adjoint E₈ module category realizes a nonbraidable based ring -/

open CatLib CategoryTheory CatLib.RankFour
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

example : Nonempty (FusionTable.Realization.{1,0} ℂ Model.adjointE8.table_laws) :=
  ⟨AdjointE8.realization⟩

example : Model.adjointE8.Represents AdjointE8.Category := AdjointE8.represents

example : Nat.card (SimpleClass AdjointE8.Category) = 4 := AdjointE8.rank

example : IsEmpty (BraidedCategory AdjointE8.Category) :=
  Model.adjointE8_no_braiding AdjointE8.labels AdjointE8.table

#print axioms CatLib.tensorFunctor_induction_products
#print axioms CatLib.RankFour.AdjointE8.even_products
#print axioms CatLib.RankFour.AdjointE8.table
#print axioms CatLib.RankFour.AdjointE8.adjoint_property
#print axioms CatLib.RankFour.AdjointE8.represents
