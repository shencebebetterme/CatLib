/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:47:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.LeftEncoding
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Insert

/-! # Reducing a coend coefficient with a counit on the first input -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Braided.Coefficient
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
variable [BraidedCategory C] [RigidCategory C] (p : Universal (𝟭 C) (𝟭 C))
local notation "H" => Universal.obj p

def counit : H ⟶ 𝟙_ C := p.desc (rightUnitorNatIso C).inv

omit [BraidedCategory C] [RigidCategory C] in
theorem counit_spec (X : C) :
    p.part.app X ≫ X ◁ counit p = (ρ_ X).inv :=
  p.fac (rightUnitorNatIso C).inv X

omit [RigidCategory C] in
theorem discard (X Y : C) :
    (p.part.app X ⊗ₘ p.part.app Y) ≫ tensorμ X H Y H ≫
      (X ⊗ Y) ◁ (counit p ▷ H ≫ (λ_ H).hom) =
    X ◁ p.part.app Y ≫ (α_ X Y H).inv := by
  have h : (X ◁ counit p ⊗ₘ 𝟙 (Y ⊗ H)) ≫ tensorμ X (𝟙_ C) Y H =
      tensorμ X H Y H ≫ (X ⊗ Y) ◁ (counit p ▷ H) := by
    simpa using tensorμ_natural (𝟙 X) (counit p) (𝟙 Y) (𝟙 H)
  rw [whiskerLeft_comp,← assoc (tensorμ _ _ _ _),← h,assoc,tensorHom_comp_tensorHom_assoc,
      counit_spec]
  erw [comp_id,tensorμ,braiding_tensorUnit_left]
  monoidal

omit [RigidCategory C] in
theorem decode_one {B : C} (g : H ⟶ B ⊗ B) (X Y : C) :
    decode p (counit p ▷ H ≫ (λ_ H).hom ≫ g) X Y =
      X ◁ p.part.app Y ≫ (α_ X Y H).inv ≫ (β_ X Y).hom ▷ H ≫
        (Y ⊗ X) ◁ g ≫ tensorμ Y X B B := by
  unfold decode
  rw [← assoc (counit p ▷ H),MonoidalCategory.tensorHom_def' (β_ X Y).hom,
    whiskerLeft_comp,assoc,assoc,← whisker_exchange_assoc,
    ← assoc (tensorμ _ _ _ _),← assoc,discard,assoc]

omit [RigidCategory C] in
@[reassoc]
theorem insert {A K L Y : C} (d : Y ⟶ Y ⊗ L) (t : L ⟶ A ⊗ K) (X : C) :
    X ◁ d ≫ (α_ X Y L).inv ≫ (β_ X Y).hom ▷ L ≫ (Y ⊗ X) ◁ t ≫ tensorμ Y X A K =
    Insert.place (d ≫ Y ◁ t ≫ (α_ Y A K).inv) X := by
  rw [Insert.place,braiding_tensor_right_hom,tensorμ,← whisker_exchange_assoc]
  monoidal

omit [RigidCategory C] in
theorem reduce {A K B : C} (t : H ⟶ A ⊗ K) (i : A ⟶ B) (j : K ⟶ B) (X Y : C) :
    decode p (counit p ▷ H ≫ (λ_ H).hom ≫ t ≫ (i ⊗ₘ j)) X Y =
      Insert.place (p.part.app Y ≫ Y ◁ t ≫ (α_ Y A K).inv) X ≫ (Y ◁ i ⊗ₘ X ◁ j) := by
  rw [decode_one,whiskerLeft_comp,assoc,tensorμ_natural_right]
  exact insert_assoc (Y := Y) (L := H) (p.part.app Y) t X _

end CatLib.HopfDouble.Braided.Coefficient
