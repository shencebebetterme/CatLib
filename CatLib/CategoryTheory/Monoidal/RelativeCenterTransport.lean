/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 06:40:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import CatLib.CategoryTheory.Monoidal.RelativeCenterRetract

/-! # Transport of central crossings by a tensor functor

A strong monoidal functor `F : C → D` carries `(X,c) ∈ Z(C)` to a
half-braiding on `F(X)` relative to `F`. On a test object `S` its
crossing is `μ⁻¹ ∘ F(c_S) ∘ μ`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]
namespace RelativeHalfBraiding

/-- Transport a crossing `X ⊗ S ≅ S ⊗ X` across the tensorator of `F`. -/
def mapCrossing {X S : C} (b : X ⊗ S ≅ S ⊗ X) : F.obj X ⊗ F.obj S ≅ F.obj S ⊗ F.obj X :=
  μIso F X S ≪≫ F.mapIso b ≪≫ (μIso F S X).symm

@[reassoc] theorem mapCrossing_hom {X S : C} (b : X ⊗ S ≅ S ⊗ X) :
    (mapCrossing F b).hom = μ F X S ≫ F.map b.hom ≫ δ F S X := rfl

/-- Transport commutes with moving one object past two consecutive tests. -/
theorem mapCrossTests {X S T : C} (a : X ⊗ S ≅ S ⊗ X) (b : X ⊗ T ≅ T ⊗ X) :
    F.obj X ◁ μ F S T ≫ (mapCrossing F (crossTests a b)).hom =
      (crossTests (mapCrossing F a) (mapCrossing F b)).hom ≫ μ F S T ▷ F.obj X := by
  simp only [mapCrossing_hom, crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map_comp, map_associator, map_associator_inv, map_whiskerLeft,
    map_whiskerRight, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [μ_δ_assoc, μ_δ, Category.comp_id, whiskerLeft_μ_δ_assoc]

/-- Transport commutes with moving two consecutive factors past one test. -/
theorem mapCrossProduct {X Y S : C} (a : X ⊗ S ≅ S ⊗ X) (b : Y ⊗ S ≅ S ⊗ Y) :
    μ F X Y ▷ F.obj S ≫ (mapCrossing F (crossProduct a b)).hom =
      (crossProduct (mapCrossing F a) (mapCrossing F b)).hom ≫ F.obj S ◁ μ F X Y := by
  simp only [mapCrossing_hom, crossProduct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, F.map_comp, map_associator, map_associator_inv, map_whiskerLeft,
    map_whiskerRight, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [μ_δ_assoc, μ_δ, Category.comp_id, whiskerRight_μ_δ_assoc]

/-- A central object of `C` has a relative half-braiding on its image in `D`. -/
def ofTensorFunctor (Z : Center C) : RelativeHalfBraiding F (F.obj Z.1) where
  β S := mapCrossing F (Z.2.β S)
  naturality f := by
    simp only [mapCrossing_hom, μ_natural_right_assoc]
    rw [← F.map_comp_assoc, Z.2.naturality, F.map_comp]
    simp only [Category.assoc, δ_natural_left]
  monoidal S T := by
    have hx : Z.2.β (S ⊗ T) = crossTests (Z.2.β S) (Z.2.β T) := Iso.ext (Z.2.monoidal S T)
    rw [hx]
    simpa only [μIso_hom, crossTests, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Category.assoc] using mapCrossTests F (Z.2.β S) (Z.2.β T)
end RelativeHalfBraiding

namespace RelativeCenter
open RelativeHalfBraiding

/-- The canonical functor `Z(C) → Z_F(D)` sends a central map `f` to `F(f)`. -/
def push : Center C ⥤ RelativeCenter F where
  obj Z := ⟨F.obj Z.1, ofTensorFunctor F Z⟩
  map {Z W} f := ⟨F.map f.f, fun S => by
    change F.map f.f ▷ F.obj S ≫ (mapCrossing F _).hom = (mapCrossing F _).hom ≫ F.obj S ◁ F.map f.f
    simp only [mapCrossing_hom, Category.assoc, μ_natural_left_assoc]
    rw [← F.map_comp_assoc, f.comm, F.map_comp, Category.assoc, δ_natural_right]⟩
  map_id Z := Hom.ext (F.map_id _)
  map_comp f g := Hom.ext (F.map_comp f.f g.f)

/-- The image of the central unit uses the unit comparison `𝟙_D ≅ F(𝟙_C)`. -/
def pushUnitIso : 𝟙_ (RelativeCenter F) ≅ (push F).obj (𝟙_ (Center C)) :=
  isoMk (εIso F) fun S => by
    change ε F ▷ F.obj S ≫ (mapCrossing F (λ_ S ≪≫ (ρ_ S).symm)).hom =
      ((λ_ (F.obj S)).hom ≫ (ρ_ (F.obj S)).inv) ≫ F.obj S ◁ ε F
    simp only [mapCrossing_hom, Iso.trans_hom, Iso.symm_hom, F.map_comp,
      map_leftUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc, μ_δ, Category.comp_id]
    rw [← comp_whiskerRight_assoc, ε_η, id_whiskerRight, Category.id_comp]

/-- The tensorator on images of central objects has underlying arrow `μ_{X,Y}`. -/
def pushTensorIso (X Y : Center C) : (push F).obj X ⊗ (push F).obj Y ≅ (push F).obj (X ⊗ Y) :=
  isoMk (μIso F X.1 Y.1) fun S => (mapCrossProduct F (X.2.β S) (Y.2.β S))

instance : (push F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := pushUnitIso F
  μIso := pushTensorIso F
  μIso_hom_natural_left := fun f Y => Hom.ext (μ_natural_left F f.f Y.1)
  μIso_hom_natural_right := fun X g => Hom.ext (μ_natural_right F X.1 g.f)
  associativity := fun X Y Z => Hom.ext (Functor.LaxMonoidal.associativity F X.1 Y.1 Z.1)
  left_unitality := fun X => Hom.ext (Functor.LaxMonoidal.left_unitality F X.1)
  right_unitality := fun X => Hom.ext (Functor.LaxMonoidal.right_unitality F X.1) }

section Full
variable [F.Full] [F.Faithful]

/-- Lift the relative crossing at `F(S)` to `X ⊗ S ≅ S ⊗ X`. -/
def preimageCrossing {X : C} (b : RelativeHalfBraiding F (F.obj X)) (S : C) :
    X ⊗ S ≅ S ⊗ X := F.preimageIso ((μIso F X S).symm ≪≫ b.β S ≪≫ μIso F S X)

private theorem map_preimageCrossing {X : C} (b : RelativeHalfBraiding F (F.obj X)) (S : C) :
    mapCrossing F (preimageCrossing F b S) = b.β S := by
  apply Iso.ext
  simp [mapCrossing_hom, preimageCrossing]

/-- For fully faithful `F`, a relative half-braiding on `F(X)` lifts to
an ordinary half-braiding on `X`. -/
def preimageHalfBraiding {X : C} (b : RelativeHalfBraiding F (F.obj X)) : HalfBraiding X where
  β := preimageCrossing F b
  naturality {U V} f := by
    apply F.map_injective
    have w := b.naturality f
    rw [← map_preimageCrossing F b U, ← map_preimageCrossing F b V] at w
    simp only [mapCrossing_hom, μ_natural_right_assoc, Category.assoc, δ_natural_left] at w
    have h := (cancel_epi (μ F X U)).mp w
    apply (cancel_mono (δ F V X)).mp
    simpa only [F.map_comp, Category.assoc] using h
  monoidal U V := by
    let v := preimageCrossing F b
    have eq := b.monoidal U V
    have h := mapCrossTests F (v U) (v V)
    simp only [v, map_preimageCrossing, crossTests, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at h
    rw [← map_preimageCrossing F b (U ⊗ V)] at eq
    have w := (cancel_epi (F.obj X ◁ μ F U V)).mp (eq.trans h.symm)
    simp only [mapCrossing_hom] at w
    have t := (cancel_epi (μ F X (U ⊗ V))).mp w
    exact F.map_injective ((cancel_mono (δ F (U ⊗ V) X)).mp t)

/-- Central maps between images lift uniquely for fully faithful `F`. -/
instance : (push F).Full where
  map_surjective {X Y} f := by
    let g := F.preimage f.f
    refine ⟨⟨g, fun T => ?_⟩, Hom.ext (F.map_preimage _)⟩
    have t := f.comm T
    change f.f ▷ F.obj T ≫ (mapCrossing F (Y.2.β T)).hom =
      (mapCrossing F (X.2.β T)).hom ≫ F.obj T ◁ f.f at t
    rw [← F.map_preimage f.f] at t
    simp only [mapCrossing_hom, μ_natural_left_assoc, Category.assoc, δ_natural_right] at t
    apply F.map_injective
    apply (cancel_mono (δ F T Y.1)).mp
    have h := (cancel_epi (μ F X.1 T)).mp t
    simpa only [F.map_comp, Category.assoc] using h

/-- If the carrier of a relative central object lifts through fully faithful `F`,
the relative central object itself belongs to the image of `Z(C)`. -/
theorem mem_essImage_push {Z : RelativeCenter F} {X : C} (e : F.obj X ≅ Z.1) :
    (push F).essImage Z := by
  let W := retractObj (𝟙 Z) e.hom e.inv e.hom_inv_id e.inv_hom_id
  let b : RelativeHalfBraiding F (F.obj X) := W.2
  refine ⟨⟨X, preimageHalfBraiding F b⟩, ⟨isoMk e (fun T => ?_)⟩⟩
  change e.hom ▷ F.obj T ≫ (Z.2.β T).hom =
    (mapCrossing F (preimageCrossing F b T)).hom ≫ F.obj T ◁ e.hom
  rw [map_preimageCrossing]
  exact (retractCrossing_incl (𝟙 Z) e.hom e.inv e.hom_inv_id e.inv_hom_id T).symm
end Full

instance [F.Faithful] : (push F).Faithful where
  map_injective eq := Center.ext _ _ (F.map_injective (congrArg Hom.f eq))

instance [F.IsEquivalence] : (push F).IsEquivalence where
  essSurj := ⟨fun Z => mem_essImage_push F (F.objObjPreimageIso Z.1)⟩

omit [MonoidalCategory C] [F.Monoidal] in
/-- It suffices to test a central morphism on the objects of an essentially surjective functor. -/
theorem comm_of_image [F.EssSurj] {X Y : Center D} (f : X.1 ⟶ Y.1)
    (h : ∀ U : C, f ▷ F.obj U ≫ (Y.2.β (F.obj U)).hom =
      (X.2.β (F.obj U)).hom ≫ F.obj U ◁ f) (T : D) :
    f ▷ T ≫ (Y.2.β T).hom = (X.2.β T).hom ≫ T ◁ f := by
  let i := F.objObjPreimageIso T
  apply (cancel_epi (X.1 ◁ i.hom)).mp
  erw [whisker_exchange_assoc f i.hom, Y.2.naturality, ← Category.assoc, h, Category.assoc,
    X.2.naturality_assoc, whisker_exchange]

section Extend
variable [F.IsEquivalence]

/-- Extending a relative crossing along an equivalence gives a natural
isomorphism `X ⊗ (−) ≅ (−) ⊗ X` on the entire target. -/
def extendedCrossing {X : D} (b : RelativeHalfBraiding F X) : tensorLeft X ≅ tensorRight X :=
  ((Functor.whiskeringLeft C D D).obj F).preimageIso
    (NatIso.ofComponents b.β (fun f => b.naturality f))

@[simp] theorem extendedCrossing_image {X : D} (b : RelativeHalfBraiding F X) (U : C) :
    (extendedCrossing F b).hom.app (F.obj U) = (b.β U).hom :=
  NatTrans.congr_app (((Functor.whiskeringLeft C D D).obj F).map_preimage _) U

private theorem crossTests_natural {X : D} (b : ∀ A : D, X ⊗ A ≅ A ⊗ X)
    (nat : ∀ {A B : D} (q : A ⟶ B), X ◁ q ≫ (b B).hom = (b A).hom ≫ q ▷ X)
    {S S' T T' : D} (f : S ⟶ S') (g : T ⟶ T') :
    X ◁ (f ⊗ₘ g) ≫ (crossTests (b S') (b T')).hom =
      (crossTests (b S) (b T)).hom ≫ (f ⊗ₘ g) ▷ X := by
  have first (U : D) : X ◁ (f ▷ U) ≫ (crossTests (b S') (b U)).hom =
      (crossTests (b S) (b U)).hom ≫ (f ▷ U) ▷ X := by
    simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, nat, comp_whiskerRight,
      Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
    simp only [Category.assoc]
  have second (U : D) : X ◁ (U ◁ g) ≫ (crossTests (b U) (b T')).hom =
      (crossTests (b U) (b T)).hom ≫ (U ◁ g) ▷ X := by
    simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, nat, whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle]
    simp only [Category.assoc]
  rw [tensorHom_def, whiskerLeft_comp, Category.assoc, second, ← Category.assoc, first,
    comp_whiskerRight, Category.assoc]

/-- The relative hexagon extends along a tensor equivalence, so a crossing
tested on the objects `F(S)` determines a half-braiding on all of `D`. -/
def extendHalfBraiding {X : D} (b : RelativeHalfBraiding F X) : HalfBraiding X where
  β := (extendedCrossing F b).app
  naturality f := (extendedCrossing F b).hom.naturality f
  monoidal S T := by
    let v := extendedCrossing F b
    have onImage (U V : C) : (v.app (F.obj U ⊗ F.obj V)).hom =
        (crossTests (v.app (F.obj U)) (v.app (F.obj V))).hom := by
      apply (cancel_mono (μ F U V ▷ X)).mp
      have nat := (v.hom.naturality (μ F U V)).symm
      change v.hom.app _ ≫ μ F U V ▷ X = X ◁ μ F U V ≫ v.hom.app _ at nat
      erw [nat]
      simpa only [v, Iso.app_hom, extendedCrossing_image, μIso_hom, crossTests, Iso.trans_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] using b.monoidal U V
    let i := F.objObjPreimageIso S
    let j := F.objObjPreimageIso T
    change (v.app (S ⊗ T)).hom = (crossTests (v.app S) (v.app T)).hom
    apply (cancel_epi (X ◁ (i.hom ⊗ₘ j.hom))).mp
    exact (v.hom.naturality (i.hom ⊗ₘ j.hom)).trans
      (((congrArg (· ≫ (i.hom ⊗ₘ j.hom) ▷ X) (onImage _ _))).trans
        (crossTests_natural v.app (fun f => v.hom.naturality f) i.hom j.hom).symm)

instance : (restrict F).Full where
  map_surjective f := ⟨⟨f.f, comm_of_image F f.f f.comm⟩, Hom.ext rfl⟩

instance : (restrict F).EssSurj where
  mem_essImage Z := ⟨⟨Z.1, extendHalfBraiding F Z.2⟩, ⟨isoMk (Iso.refl _) fun U => by
    change 𝟙 Z.1 ▷ F.obj U ≫ (Z.2.β U).hom =
      (extendedCrossing F Z.2).hom.app (F.obj U) ≫ F.obj U ◁ 𝟙 _
    simp⟩⟩

instance : (restrict F).IsEquivalence where
  faithful := ⟨fun eq => Center.ext _ _ (congrArg Hom.f eq)⟩

/-- Extend a relative central object to the full center through an equivalence.
The carrier and underlying maps stay equal to their given values in `D`. -/
def extend : RelativeCenter F ⥤ Center D where
  obj Z := ⟨Z.1, extendHalfBraiding F Z.2⟩
  map {Z W} f := ⟨f.f, comm_of_image F (X := ⟨_,extendHalfBraiding F Z.2⟩)
    (Y := ⟨_,extendHalfBraiding F W.2⟩) f.f (fun U => by
      change f.f ▷ F.obj U ≫ (extendedCrossing F W.2).hom.app _ =
        (extendedCrossing F Z.2).hom.app _ ≫ F.obj U ◁ f.f
      rw [extendedCrossing_image, extendedCrossing_image]
      exact f.comm U)⟩

instance : (extend F).IsEquivalence := by
  let e : extend F ⋙ restrict F ≅ 𝟭 _ := NatIso.ofComponents (fun Z => isoMk (Iso.refl _) fun U => by
    change 𝟙 Z.1 ▷ F.obj U ≫ (Z.2.β U).hom =
      (extendedCrossing F Z.2).hom.app (F.obj U) ≫ F.obj U ◁ 𝟙 _
    simp) (by intro X Y f; exact Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  let : (extend F ⋙ restrict F).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right _ (restrict F)

/-- On carriers the unit comparison for extension is the identity of `𝟙_D`. -/
def extendUnitIso : 𝟙_ (Center D) ≅ (extend F).obj (𝟙_ _) :=
  Center.isoMk ⟨𝟙 _, comm_of_image F (X := 𝟙_ (Center D)) (Y := (extend F).obj (𝟙_ _)) (𝟙 _) (fun U => by
    change 𝟙 _ ▷ F.obj U ≫ (extendedCrossing F _).hom.app (F.obj U) =
      ((𝟙_ (Center D)).2.β (F.obj U)).hom ≫ F.obj U ◁ 𝟙 _
    rw [extendedCrossing_image]
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    rfl)⟩

/-- Extending a tensor product gives the product of the two extended crossings. -/
def extendTensorIso (Z W : RelativeCenter F) : (extend F).obj Z ⊗ (extend F).obj W ≅ (extend F).obj (Z ⊗ W) :=
  Center.isoMk ⟨𝟙 _, comm_of_image F (X := (extend F).obj Z ⊗ (extend F).obj W)
    (Y := (extend F).obj (Z ⊗ W)) (𝟙 _) (fun U => by
    change 𝟙 _ ▷ F.obj U ≫ (extendedCrossing F _).hom.app (F.obj U) =
      (crossProduct ((extendedCrossing F Z.2).app _) ((extendedCrossing F W.2).app _)).hom ≫ F.obj U ◁ 𝟙 _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, extendedCrossing_image]
    change (crossProduct (Z.2.β U) (W.2.β U)).hom = _
    simp only [crossProduct, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
      Iso.app_hom, extendedCrossing_image])⟩

instance : (extend F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := extendUnitIso F
  μIso := extendTensorIso F
  μIso_hom_natural_left := fun f Z => Center.ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  μIso_hom_natural_right := fun Z f => Center.ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity := fun X Y Z => by
    apply Center.ext
    change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom = (α_ X.1 Y.1 Z.1).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := fun X => by
    apply Center.ext
    change (λ_ X.1).hom = 𝟙 _ ▷ X.1 ≫ 𝟙 _ ≫ (λ_ X.1).hom
    simp
  right_unitality := fun X => by
    apply Center.ext
    change (ρ_ X.1).hom = X.1 ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.1).hom
    simp }
end Extend

end RelativeCenter

namespace FusionCenter
open RelativeHalfBraiding RelativeCenter
variable [F.IsEquivalence]

/-- The functor on centers induced by a tensor equivalence. Its underlying
object is `F(X)` and its crossing at `F(S)` is `μ⁻¹ ∘ F(c_S) ∘ μ`. -/
abbrev mapEquivalence : Center C ⥤ Center D := push F ⋙ extend F

instance : (mapEquivalence F).Braided where
  braided X Y := by
    apply Center.ext
    change (𝟙 _ ≫ μ F X.1 Y.1) ≫ F.map (X.2.β Y.1).hom =
      (extendedCrossing F (ofTensorFunctor F X)).hom.app (F.obj Y.1) ≫ 𝟙 _ ≫ μ F Y.1 X.1
    rw [extendedCrossing_image]
    change _ = (μ F X.1 Y.1 ≫ F.map _ ≫ δ F Y.1 X.1) ≫ 𝟙 _ ≫ μ F Y.1 X.1
    simp

end FusionCenter
end CatLib
