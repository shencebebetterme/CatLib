/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import CatLib.TensorCategory.Ribbon.Structure

public import CatLib.FusionCategory.Center.Pivotal

/-! # The Drinfeld natural isomorphism and the twist induced by a center pivot -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CatLib
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
attribute [local instance] centerRigid

/-- Forgetting the center Drinfeld isomorphism gives precisely the Drinfeld map
obtained by contracting the half-braiding in the underlying category. -/
theorem centerDrinfeldIso_underlying (Z : Center C) : (drinfeldIso Z).hom.f = centerDrinfeld Z := by
  have h := congrArg Center.Hom.f (drinfeldIso_evaluation Z)
  let u : Z.1 ⟶ ((Z.1ᘁ : C)ᘁ : C) := (drinfeldIso Z).hom.f
  have hcap : u ▷ (Z.1ᘁ : C) ≫ ε_ (Z.1ᘁ : C) ((Z.1ᘁ : C)ᘁ) =
      centerDrinfeld Z ▷ (Z.1ᘁ : C) ≫ ε_ (Z.1ᘁ : C) ((Z.1ᘁ : C)ᘁ) :=
    h.trans (centerDrinfeld_evaluation Z).symm
  change u = centerDrinfeld Z
  apply (cancel_mono (λ_ ((Z.1ᘁ : C)ᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation u,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation (centerDrinfeld Z), hcap]

/-- The natural automorphism specified by θ followed by Drinfeld equals the pivot. -/
def centerTwistAut (p : PivotalStructure C) : 𝟭 (Center C) ≅ 𝟭 (Center C) :=
  (centerPivotal p).iso ≪≫ (drinfeldNatIso (Center C)).symm

theorem centerTwistAut_induced (p : PivotalStructure C) (Z : Center C) :
    ((centerTwistAut p).hom.app Z).f ≫ centerDrinfeld Z = p.iso.hom.app Z.1 := by
  rw [← centerDrinfeldIso_underlying]
  change ((p.iso.hom.app Z.1 ≫ (drinfeldIso Z).inv.f) ≫ (drinfeldIso Z).hom.f) = _
  rw [Category.assoc, ← Center.comp_f, Iso.inv_hom_id, Center.id_f]
  exact Category.comp_id _

end CatLib.FusionCenter
