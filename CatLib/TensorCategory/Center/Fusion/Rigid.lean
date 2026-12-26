/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.TensorCategory.Center.Forget
public import CatLib.TensorCategory.Center.Dual

/-! # Underlying duals in the Drinfeld center

For the rigid structure of `CatLib.FusionCenter`, the cup, cap and mates
are the corresponding morphisms of the base category. The formula for the
dual crossing follows by transposing the cup relation.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory ExactPairing
namespace CategoryTheory.Center
attribute [local instance] CatLib.FusionCenter.centerRigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The half-braiding on a right dual is the rotation of the inverse crossing. -/
theorem dual_crossing_eq_rotate (X : Center C) (U : C) :
    ((Xᘁ : Center C).2.β U).hom =
      rotate X.1 (X.1ᘁ : C) (X.2.β U).inv := by
  refine ExactPairing.eq_rotate X.1 (X.1ᘁ : C) _
    (CatLib.FusionCenter.dualCrossing (D := X.1ᘁ) X.2 U) ?_
  have h := CatLib.FusionCenter.dualCrossing_cup_central (D := X.1ᘁ) X.2 U
  apply (cancel_mono (α_ X.1 U (X.1ᘁ)).inv).mp
  apply (cancel_mono ((X.2.β U).hom ▷ (X.1ᘁ))).mp
  apply (cancel_mono (α_ U X.1 (X.1ᘁ)).hom).mp
  simp only [Category.assoc, h, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc]

@[simp]
theorem rightDual_fst (X : Center C) : (Xᘁ : Center C).1 = (X.1)ᘁ :=
  rfl

@[simp]
theorem coevaluation_f (X : Center C) :
    (η_ X (Xᘁ : Center C)).f = η_ X.1 (X.1)ᘁ :=
  rfl

@[simp]
theorem evaluation_f (X : Center C) :
    (ε_ X (Xᘁ : Center C)).f = ε_ X.1 (X.1)ᘁ :=
  rfl

@[simp]
theorem rightAdjointMate_f {X Y : Center C} (f : X ⟶ Y) : (fᘁ).f = (f.f)ᘁ := by
  simp only [rightAdjointMate, comp_f, whiskerLeft_f, whiskerRight_f, associator_inv_f,
    coevaluation_f, evaluation_f, rightUnitor_inv_f, leftUnitor_hom_f]
  rfl

end CategoryTheory.Center
