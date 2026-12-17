/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:59:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PositiveBraid
public import CatLib.FusionCategory.Frobenius.SwitchClosure

/-! # Adding and closing the first strand at a cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

variable {r}

def pass (X Y Z : C) := (α_ X Y Z).inv ≫ slide X Y Z

theorem pass_eq (X Y Z : C) :
    pass X Y Z = (β_ (Y ⊗ Z) X).inv ≫ (α_ Y Z X).hom ≫ Y ◁ (β_ Z X).hom := by
  rw [braiding_tensor_left_inv]
  simp only [pass,slide,Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,
    Iso.inv_hom_id,whiskerLeft_id,Category.comp_id]

namespace Family
variable (P : Family r Y)

theorem add_first (A : Word C) {f} (h : P.holds U V f) :
    P.holds (A.pair U) (A.pair V) (A.obj ◁ f ≫ pass A.obj Y V.obj) := by
  have ht := P.pre (Framed.braid r U A).symm (P.post (P.add A h) (Framed.braid r V A))
  rw [pass_eq,braiding_inv_naturality_right_assoc]
  simpa only [Iso.symm_hom,Category.assoc] using ht

local notation "p" => r.toBraidingTwist.toPivotal

theorem first (A : Word C) (f : A.obj ⊗ U.obj ⟶ A.obj ⊗ (Y ⊗ V.obj))
    (h : P.holds (A.pair U) (A.pair V) (f ≫ pass A.obj Y V.obj)) :
    P.holds U V (front (rotationCup p A.obj) (ε_ A.obj (A.objᘁ)) f) := by
  have ht := P.loop (P.pre (Framed.braid r U A) (P.post h (Framed.braid r V A).symm))
  rw [← switch]
  convert ht using 2
  simp only [pass_eq,Iso.symm_hom,Category.assoc,← whiskerLeft_comp_assoc,Iso.hom_inv_id,
    whiskerLeft_id,Category.id_comp,Category.comp_id]

end Family

end CatLib.Frobenius.Alexander
