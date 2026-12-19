/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:16:22 +08:00
-/
module

public import CatLib.FusionCategory.Center.ExchangeSections

/-! # The square of the exchange equivalence and the balancing twist -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
open BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "U" => Center.forget C

local notation "E" => exchange C

theorem exchange_crossing_inv (Z : Center C) (Y : C) :
    (((E).obj Z).2.β Y).inv =
      (β_ Y Z.1).hom ≫ (Z.2.β Y).hom ≫ (β_ Z.1 Y).inv := by
  apply (cancel_epi (((E).obj Z).2.β Y).hom).mp
  rw [Iso.hom_inv_id,exchange_crossing,assoc,assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

theorem exchange_square_tensor (Z W : Center C) :
    (μ ((E) ⋙ E) Z W).f = (doubleBraiding Z.1 W.1).hom := by
  change (μ (E) ((E).obj Z) ((E).obj W)).f ≫ (μ (E) Z W).f = _
  rw [exchange_tensor,exchange_tensor,exchange_crossing_inv]
  change ((β_ Z.1 W.1).hom ≫ (β_ W.1 Z.1).hom ≫ (Z.2.β W.1).hom ≫ (β_ Z.1 W.1).inv) ≫ _ = _
  rw [assoc,assoc,assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,comp_id]
  rfl

variable (t : BraidingTwist C)

@[reassoc] private theorem twist_product (X Y : C) :
    (t.θ.hom.app X ⊗ₘ t.θ.hom.app Y) ≫ (doubleBraiding X Y).hom = t.θ.hom.app (X ⊗ Y) := by
  let x : X ⟶ X := t.θ.hom.app X
  let y : Y ⟶ Y := t.θ.hom.app Y
  rw [t.tensor]
  change (x ⊗ₘ y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom =
    ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (x ⊗ₘ y)
  rw [braiding_naturality_assoc,braiding_naturality,assoc]

theorem twist_crossing (Z : Center C) (Y : C) :
    t.θ.hom.app Z.1 ▷ Y ≫ (doubleBraiding Z.1 Y).hom ≫ (Z.2.β Y).hom =
      (Z.2.β Y).hom ≫ Y ◁ t.θ.hom.app Z.1 ≫ (doubleBraiding Y Z.1).hom := by
  apply (cancel_epi (Z.1 ◁ t.θ.hom.app Y)).mp
  let x : Z.1 ⟶ Z.1 := t.θ.hom.app Z.1
  let y : Y ⟶ Y := t.θ.hom.app Y
  change Z.1 ◁ y ≫ x ▷ Y ≫ _ = Z.1 ◁ y ≫ (Z.2.β Y).hom ≫ Y ◁ x ≫ (doubleBraiding Y Z.1).hom
  rw [← tensorHom_def'_assoc x y,← assoc (Z.1 ◁ y),Z.2.naturality,assoc,
    ← tensorHom_def_assoc y x]
  unfold x y
  rw [twist_product_assoc,twist_product]
  exact (t.θ.hom.naturality _).symm

/-- A balancing twist makes the exchange involutive up to monoidal isomorphism. -/
theorem exchange_square (t : BraidingTwist C) : MonoidallyIsomorphic ((E) ⋙ E) (𝟭 (Center C)) := by
  let e (Z : Center C) : Z ≅ (E).obj ((E).obj Z) :=
    @Center.isoMk _ _ _ _ _ ⟨t.θ.hom.app Z.1,by
      intro Y
      rw [exchange_crossing,exchange_crossing_inv]
      change t.θ.hom.app Z.1 ▷ Y ≫ (β_ Z.1 Y).hom ≫
        ((β_ Y Z.1).hom ≫ (Z.2.β Y).hom ≫ (β_ Z.1 Y).inv) ≫ (β_ Y Z.1).inv = _
      calc
        _ = (t.θ.hom.app Z.1 ▷ Y ≫ (doubleBraiding Z.1 Y).hom ≫ (Z.2.β Y).hom) ≫
            (doubleBraiding Y Z.1).inv := by simp only [doubleBraiding,Iso.trans_hom,Iso.trans_inv,assoc]
        _ = _ := by rw [twist_crossing,assoc,assoc,Iso.hom_inv_id,comp_id]⟩ (t.θ.app Z.1).isIso_hom
  let i : 𝟭 (Center C) ≅ (E) ⋙ E := NatIso.ofComponents e fun f =>
    Center.ext _ _ (t.θ.hom.naturality f.f)
  apply MonoidallyIsomorphic.symm
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => Center.ext _ _ ?_⟩
  change 𝟙 _ ≫ t.θ.hom.app (X.1 ⊗ Y.1) = (t.θ.hom.app X.1 ⊗ₘ t.θ.hom.app Y.1) ≫
    (μ ((E) ⋙ E) X Y).f
  rw [id_comp,exchange_square_tensor,twist_product]

end CatLib.FusionCenter
