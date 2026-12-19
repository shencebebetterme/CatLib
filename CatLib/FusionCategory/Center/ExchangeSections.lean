/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:05:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeRestriction
public import CatLib.CategoryTheory.Monoidal.CenterOpposite
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # An equivalence exchanging the two central sections -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
open MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "U" => Center.forget C

local notation "O" => CenterOpposite.functor C
local notation "V" => unmopFunctor C
local instance unmopEq (D : Type*) [Category* D] [MonoidalCategory D] :
    (unmopFunctor D).IsEquivalence := inferInstanceAs (unmopEquiv D).functor.IsEquivalence

/-- Reverse the half-braiding and then restore the tensor order using the braiding. -/
abbrev exchange (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :=
  CenterOpposite.functor C ⋙ mapEquivalence (unmopFunctor C)

local notation "E" => exchange C

theorem exchange_reverses (Z W : Center C) :
    μ (E) Z W ≫ (E).map (β_ W Z).inv =
      (β_ ((E).obj Z) ((E).obj W)).hom ≫ μ (E) W Z := by
  have t : μ (O) Z W ≫ (O).map (β_ W Z).inv = (β_ ((O).obj Z) ((O).obj W)).hom ≫ μ (O) W Z := by
    let := reverseBraiding (Center C)
    let : (O).Braided := CenterOpposite.braided
    exact Functor.LaxBraided.braided (F := O) Z W
  let H := mapEquivalence (V)
  change (μ H _ _ ≫ H.map (μ (O) Z W)) ≫ H.map ((O).map (β_ W Z).inv) = _
  rw [assoc,← H.map_comp,t,H.map_comp,← assoc]
  rw [Functor.LaxBraided.braided,assoc]
  rfl

theorem exchange_crossing (Z : Center C) (Y : C) :
    (((E).obj Z).2.β Y).hom =
      (β_ Z.1 Y).hom ≫ (Z.2.β Y).inv ≫ (β_ Y Z.1).inv :=
  mapEquivalence_crossing (V) ((O).obj Z) (mop Y)

theorem exchange_tensor (Z W : Center C) :
    (μ (E) Z W).f = (β_ Z.1 W.1).hom ≫ (Z.2.β W.1).inv := by
  change (𝟙 _ ≫ (β_ Z.1 W.1).hom) ≫ (μ (O) Z W).f.unmop = _
  rw [id_comp,CenterOpposite.μ_unmop]

theorem exchange_positive : MonoidallyIsomorphic ((P) ⋙ E) (N) := by
  let e (X : C) : (E).obj ((P).obj X) ≅ (N).obj X :=
    @Center.isoMk _ _ _ _ _ ⟨𝟙 _,by
      intro Y
      rw [id_whiskerRight,whiskerLeft_id,id_comp,comp_id,exchange_crossing]
      change (β_ Y X).inv = (β_ X Y).hom ≫ (β_ X Y).inv ≫ (β_ Y X).inv
      rw [Iso.hom_inv_id_assoc]⟩ (inferInstance : IsIso (𝟙 _))
  let i : (P) ⋙ E ≅ (N) := NatIso.ofComponents e fun f =>
    Center.ext _ _ ((comp_id f).trans (id_comp _).symm)
  refine ⟨i,⟨Center.ext _ _ ?_,fun X Y => Center.ext _ _ ?_⟩⟩
  · change (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 (𝟙_ C)
    simp
  · change ((μ (E) ((P).obj X) ((P).obj Y)).f ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    rw [exchange_tensor]
    change (( (β_ X Y).hom ≫ (β_ X Y).inv) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
    rfl

theorem exchange_negative (t : BraidingTwist C) :
    MonoidallyIsomorphic ((N) ⋙ E) (P) := by
  let e (X : C) : (P).obj X ≅ (E).obj ((N).obj X) :=
    @Center.isoMk _ _ _ _ _ ⟨t.θ.hom.app X,by
      intro Y
      rw [exchange_crossing]
      change t.θ.hom.app X ▷ Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom ≫ (β_ Y X).inv =
        (β_ X Y).hom ≫ Y ◁ t.θ.hom.app X
      rw [Iso.hom_inv_id,comp_id]
      exact BraidedCategory.braiding_naturality_left (t.θ.hom.app X) Y⟩ (t.θ.app X).isIso_hom
  let i : (P) ≅ (N) ⋙ E := NatIso.ofComponents e fun f => Center.ext _ _ (t.θ.hom.naturality f)
  apply MonoidallyIsomorphic.symm
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => Center.ext _ _ ?_⟩
  change 𝟙 _ ≫ t.θ.hom.app (X ⊗ Y) = (t.θ.hom.app X ⊗ₘ t.θ.hom.app Y) ≫
    (μ (E) ((N).obj X) ((N).obj Y)).f ≫ 𝟙 _
  rw [id_comp,t.tensor,exchange_tensor,comp_id]
  change ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ _ =
    (t.θ.hom.app X ⊗ₘ t.θ.hom.app Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom
  let x : X ⟶ X := t.θ.hom.app X
  let y : Y ⟶ Y := t.θ.hom.app Y
  change ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (x ⊗ₘ y) = (x ⊗ₘ y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom
  rw [BraidedCategory.braiding_naturality_assoc x y,BraidedCategory.braiding_naturality y x,assoc]


instance : (E).IsEquivalence := by unfold exchange; infer_instance

theorem exchange_inv (X Y : Center C) :
    μ (E) X Y ≫ (E).map (β_ X Y).hom =
      (β_ ((E).obj Y) ((E).obj X)).inv ≫ μ (E) Y X := by
  rw [← cancel_epi (β_ ((E).obj Y) ((E).obj X)).hom,← assoc,← exchange_reverses,
    assoc,← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,comp_id,Iso.hom_inv_id_assoc]

instance [Preadditive C] [MonoidalPreadditive C] : (E).Additive where
  map_add := by intros; exact Center.ext _ _ rfl

instance {k : Type*} [Field k] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] : (E).Linear k where
  map_smul := by intros; exact Center.ext _ _ rfl

end CatLib.FusionCenter
