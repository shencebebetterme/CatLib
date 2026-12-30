/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:56:42 +08:00
-/
module

import CatLib.Models.IzumiXu.UnitaryEquivariantization

/-! # Unitary equivariantization and the extremal rank-five model -/

noncomputable section
open CategoryTheory CatLib CatLib.CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

section
variable {G C : Type*} [Group G] [Category* C] [UnitaryFusionCategory C]
  [CategoricalGroupAction G C] [TensorGroupAction ℂ G C]
  (L : EquivariantObject.UnitaryLifts G C)

example : Unitary.IsUnitary L.underlying := L.underlying_unitary
example {X Y : L.Category} (f : X ⟶ Y) :
    (dagger f).hom.hom = dagger f.hom.hom := L.dagger_hom f

variable [Fintype G]
example : UnitaryFusionCategory L.Category := inferInstance

example (X : EquivariantObject G C) :
    ∃ Y : EquivariantObject G C, L.objects Y ∧ Nonempty (Y ≅ X) := L.exists_representative X

example : Unitary.IsUnitary (L.model.tensorEquivalence.functor ⋙ EquivariantObject.forget G C) :=
  L.model_forget_unitary

end

section
variable {G C : Type*} [Group G] [Finite G] [Category* C] [FusionCategory ℂ C]
  [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] (U : GradedHilbert.UnitaryModel C)

example : GradedHilbert.UnitaryModel (EquivariantObject G C) := U.equivariantization G

example : U.RealizesForget G (U.equivariantization G) := U.equivariantization_forget G

end

open CatLib.IzumiXu.Reflection

example : FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws .izumiEquivariantization) :=
  unitaryRealization

example (i : Fin 5) : SimpleClass.equivOfEquivalence unitaryModel.tensorEquivalence
    (unitaryRealization.labels i) = numbering i := unitary_labels i

example : fusionGlobalFPDim (C := unitaryRealization.C) ℂ = 48 + 24 * Real.sqrt 3 :=
  unitary_global_dimension

#print axioms CatLib.CStarCategory.gram_factor
#print axioms CatLib.EquivariantObject.UnitaryLifts.exists_representative
#print axioms CatLib.EquivariantObject.UnitaryLifts.model_forget_unitary
#print axioms CatLib.GradedHilbert.UnitaryModel.equivariantization_forget
#print axioms CatLib.IzumiXu.Reflection.unitary_forget
#print axioms CatLib.IzumiXu.Reflection.unitaryRealization
#print axioms CatLib.IzumiXu.Reflection.unitary_labels
#print axioms CatLib.IzumiXu.Reflection.unitary_global_dimension
