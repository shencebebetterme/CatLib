/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:08:10 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalCrossing

/-! # Homogeneous modules under tensor products and translation

The twisted-locality equations are multiplicative on relative tensor products
and transform by conjugation under the action on modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits RightModules
set_option backward.isDefEq.respectTransparency false
variable {C G : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Group G]
    (A : Mon C) (ρ : G →* End A) {g h : G} {M N : RightModules A.X}

/-- The homogeneous equation passes to any right submodule. -/
theorem isTwistedLocal_of_mono (f : N ⟶ M) [Mono f.f] (m : IsTwistedLocal A ρ g M) :
    IsTwistedLocal A ρ g N := by
  apply (cancel_mono f.f).mp
  rw [Category.assoc, Category.assoc, ← RightModules.hom_comm A.X f,
    ← doubleBraiding_naturality_left_assoc, m, whisker_exchange_assoc]

/-- Translation by `h` conjugates the degree. -/
theorem isTwistedLocal_twist (m : IsTwistedLocal A ρ g M) (h : G) :
    IsTwistedLocal A ρ (h*g*h⁻¹) ((twist A ρ h).obj M) := by
  change (doubleBraiding M.A A.X).hom ≫ M.A ◁ actHom A ρ h⁻¹ ≫ M.a =
    M.A ◁ actHom A ρ _ ≫ M.A ◁ actHom A ρ h⁻¹ ≫ M.a
  have slide : M.A ◁ actHom A ρ h⁻¹ ≫ (doubleBraiding M.A A.X).hom =
      (doubleBraiding M.A A.X).hom ≫ M.A ◁ actHom A ρ h⁻¹ := by simp [doubleBraiding]
  rw [← Category.assoc, ← slide, Category.assoc, m, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, actHom_comp, actHom_comp]
  simp [mul_assoc]

variable [IsCommMonObj A.X] [HasCoequalizers C]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorLeft U)]
    [∀ U : C, PreservesColimitsOfSize.{0,0} (tensorRight U)]

/-- The degree of the relative tensor product of two homogeneous modules is
the product in the original order. -/
theorem isTwistedLocal_tensor (m : IsTwistedLocal A ρ g M) (n : IsTwistedLocal A ρ h N) :
    IsTwistedLocal A ρ (g*h) (M ⊗ N) := by
  let q := tensorQuotient M N
  have bal : (α_ M.A A.X N.A).hom ≫ M.A ◁ (β_ A.X N.A).hom ≫ M.A ◁ N.a ≫ q =
      M.a ▷ N.A ≫ q := by
    change _ = M.a ▷ N.A ≫ tensorQuotient M N
    rw [tensorQuotient_balanced]
    simp only [RightModuleObject.braidedLeftAction, RightModules.action, whiskerLeft_comp, Category.assoc]
    rfl
  apply (cancel_epi (q ▷ A.X)).mp
  erw [doubleBraiding_naturality_left_assoc, ← whisker_exchange_assoc q (actHom A ρ (g*h)⁻¹), tensorQuotient_action]
  change ((β_ (M.A ⊗ N.A) A.X).hom ≫ (β_ A.X (M.A ⊗ N.A)).hom) ≫ _ = _
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  erw [bal, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, m, comp_whiskerRight,
    Category.assoc, ← bal]
  rw [associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, ← braiding_naturality_right, whiskerLeft_comp_assoc]
  have nn : M.A ◁ (β_ N.A A.X).hom ≫ M.A ◁ (β_ A.X N.A).hom ≫ M.A ◁ N.a =
      M.A ◁ N.A ◁ actHom A ρ h⁻¹ ≫ M.A ◁ N.a := by
    simpa only [IsTwistedLocal, doubleBraiding, Iso.trans_hom, whiskerLeft_comp, Category.assoc]
      using congrArg (M.A ◁ ·) n
  rw [← Category.assoc (M.A ◁ (β_ A.X N.A).hom), ← Category.assoc (M.A ◁ (β_ N.A A.X).hom), nn]
  simp only [Category.assoc]
  erw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, actHom_comp, mul_inv_rev, associator_naturality_right_assoc]

end CatLib.GaloisAlgebra
