/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:54:28 +08:00
-/
import CatLib.TensorCategory.Equivariantization.SimpleCarrier

/-! EGNO 4.15.8–9. Forgetting a simple object gives a single orbit of simples. -/

open CategoryTheory CatLib CatLib.CategoricalGroupAction CatLib.EquivariantObject
noncomputable section

variable (k : Type*) [Field k] {G C : Type*} [Group G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C]

section
variable [∀ g : G, (act C g).Linear k]

example (X : C) (Y : EquivariantObject G C) (g : G) :
    (X ⟶ Y.obj) ≃ₗ[k] ((act C g).obj X ⟶ Y.obj) :=
  homActObjEquiv k X Y g

example (X : C) (Y : EquivariantObject G C) (g : G) :
    Module.finrank k ((act C g).obj X ⟶ Y.obj) = Module.finrank k (X ⟶ Y.obj) :=
  finrank_hom_act_obj k X Y g

end

section
variable [Finite G] {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y] {f : X ⟶ Y.obj}

example (hf : f ≠ 0) : Epi (inductionDesc (Y := Y) f) :=
  inductionDesc_epi_of_simple (Y := Y) hf

example (hf : f ≠ 0) (finite : HasFiniteLength Y.obj) :
    IsFiniteSemisimple Y.obj ∧ IsSplitEpi (inductionDesc (Y := Y) f).hom :=
  semisimple_obj_and_split (Y := Y) hf finite

variable [LocallyFinite k C]
include k

example : IsFiniteSemisimple Y.obj := semisimple_obj_of_simple k Y

example (hf : f ≠ 0) (Z : C) [Simple Z] :
    (∃ t : Z ⟶ Y.obj, t ≠ 0) ↔ ∃ g : G, Nonempty (Z ≅ (act C g).obj X) :=
  exists_nonzero_iff_orbit k (Y := Y) hf Z

end

#print axioms act_comp_u_ne_zero
#print axioms homActObjEquiv
#print axioms homActObjEquiv_apply
#print axioms finrank_hom_act_obj
#print axioms inductionDesc_epi_of_simple
#print axioms semisimple_obj_induction
#print axioms semisimple_obj_and_split
#print axioms semisimple_obj_of_simple
#print axioms exists_iso_act_of_nonzero
#print axioms exists_nonzero_iff_orbit
