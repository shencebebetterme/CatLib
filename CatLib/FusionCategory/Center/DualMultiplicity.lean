/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:25:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Center.Linear

/-! # Simultaneous duality of restriction and induction multiplicities -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

/-- Maps between semisimple objects have the same dimension in either direction. -/
theorem hom_finrank_symmetric (A B : C) : Module.finrank k (A ⟶ B)=Module.finrank k (B ⟶ A) := by
  have ab := hom_finrank_image k (𝟭 C) A B
  have ba := hom_finrank_image k (𝟭 C) B A
  refine ab.trans ((Finset.sum_congr rfl (fun i _ => ?_)).trans ba.symm)
  change Module.finrank k (i.rep ⟶ B) * Module.finrank k (A ⟶ i.rep) =
    Module.finrank k (i.rep ⟶ A) * Module.finrank k (B ⟶ i.rep)
  rw [← simple_hom_finrank_swap k i.rep A,← simple_hom_finrank_swap k i.rep B,mul_comm]

/-- Tensor adjunctions transfer a Hom between right duals to the reversed Hom. -/
theorem rightDual_hom_finrank (A B : C) :
    Module.finrank k ((Aᘁ : C) ⟶ (Bᘁ : C)) = Module.finrank k (A ⟶ B) := by
  let E := Linear.homCongr k (Iso.refl (Aᘁ : C)) (λ_ (Bᘁ : C)).symm ≪≫ₗ
    (tensorRightHomLinearEquiv k (Aᘁ : C) B (Bᘁ : C) (𝟙_ C)).symm ≪≫ₗ
    tensorLeftHomLinearEquiv k B A (Aᘁ : C) (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (Iso.refl B) (ρ_ A)
  exact E.finrank_eq.trans (hom_finrank_symmetric k B A)

variable [IsFusionCategory k (Center C)]

/-- Simultaneously dualizing the simple central label and the object preserves
its induced multiplicity. This also holds for non-simple `V`. -/
theorem dual_restriction_multiplicity (j : SimpleClass (Center C)) (V : C) :
    Module.finrank k ((fusionDualClass k j).rep.1 ⟶ (Vᘁ : C)) =
      Module.finrank k (j.rep.1 ⟶ V) := by
  let e := @SimpleClass.repOfIso _ _ _ (j.repᘁ : Center C) (simple_rightDual k j.rep)
  exact (Linear.homCongr k ((Center.forget C).mapIso e) (Iso.refl (Vᘁ : C))).finrank_eq.trans
    (rightDual_hom_finrank k j.rep.1 V)

end CatLib.FusionCenter
