/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:43:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.AmbientConstituents
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # Constituents under a tensor adjunction

The multiplicity of a target simple in an image may be read on
the right adjoint. In particular the lifts of the tensor unit are
exactly the constituents of the induced algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorConstituents
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Monoidal] [F.Linear k] {U : D ⥤ C} (adj : F ⊣ U)

omit [F.Linear k] in
theorem occurs_iff_coeff_pos (i : SimpleClass C) (x : SimpleClass D) :
    (ofFunctor k F).occurs i x ↔ 0 < FusionCenter.restrictionCoeff k F x i :=
  by
    change (∃ f : x.rep ⟶ F.obj i.rep, f ≠ 0) ↔ 0 < Module.finrank k (x.rep ⟶ F.obj i.rep)
    exact Module.finrank_pos_iff_exists_ne_zero.symm

include adj in
theorem occurs_adjoint_iff (i : SimpleClass C) (x : SimpleClass D) :
    (ofFunctor k F).occurs i x ↔ ∃ f : i.rep ⟶ U.obj x.rep, f ≠ 0 := by
  rw [occurs_iff_coeff_pos,← FusionCenter.adjoint_multiplicity k adj,
    Module.finrank_pos_iff_exists_ne_zero]

include adj in
theorem occurs_unit_iff (i : SimpleClass C) :
    (ofFunctor k F).occurs i (fusionUnitClass k) ↔ ∃ f : i.rep ⟶ U.obj (𝟙_ D), f ≠ 0 := by
  rw [occurs_adjoint_iff k adj]
  let e := U.mapIso (fusionUnitClassRepIso k)
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := k),
    ← Module.finrank_pos_iff_exists_ne_zero (R := k),
    (Linear.homCongr k (Iso.refl i.rep) e).finrank_eq]

end CatLib.TensorConstituents
