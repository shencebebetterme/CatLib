/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The loop convention and cup slide are adapted from quantum-topology cc485809.
-/
module

public import CatLib.ModularFunctor.PuncturedExchange
public import CatLib.CategoryTheory.Monoidal.Duality.MonoidalFamily
import CatLib.Modular.VerlindeOver
import CatLib.TensorCategory.Pivotal.Twist

/-! # The S-move with the primal strand first

The incoming cut is turned by a twist and a braiding. On the outgoing
side we use right dual representatives and undo the two evaluations
separately. This puts the two crossings on the two pairs of strands.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Arcs
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {X D Y B : C}

private theorem slideCup (n : 𝟙_ C ⟶ Y ⊗ B) (D : C) :
    (λ_ D).inv ≫ n ▷ D ≫ (α_ Y B D).hom ≫ Y ◁ (β_ B D).hom =
      (ρ_ D).inv ≫ D ◁ n ≫ (α_ D Y B).inv ≫ (β_ Y D).inv ▷ B ≫ (α_ Y D B).hom := by
  have h := braiding_naturality_left n D
  rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
  rw [← cancel_mono ((α_ Y D B).inv ≫ (β_ Y D).hom ▷ B ≫ (α_ D Y B).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, h]
  simp

private theorem crossCap (f : X ⟶ X) (e : D ⊗ X ⟶ 𝟙_ C) (Y : C) :
    X ◁ (β_ Y D).inv ≫ (α_ X Y D).inv ≫ (β_ X Y).hom ▷ D ≫ (α_ Y X D).hom ≫
        Y ◁ (f ▷ D ≫ (β_ X D).hom ≫ e) ≫ (ρ_ Y).hom =
      (α_ X D Y).inv ≫ (f ▷ D ≫ (β_ X D).hom) ▷ Y ≫ (α_ D X Y).hom ≫
        D ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (α_ D X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom := by
  have h := braiding_naturality_right X (β_ Y D).inv
  rw [braiding_tensor_right_hom, braiding_tensor_right_hom] at h
  calc
    _ = X ◁ (β_ Y D).inv ≫ (α_ X Y D).inv ≫
        ((β_ X Y).hom ≫ Y ◁ f) ▷ D ≫ (α_ Y X D).hom ≫
        Y ◁ ((β_ X D).hom ≫ e) ≫ (ρ_ Y).hom := by monoidal
    _ = (f ▷ (D ⊗ Y) ≫ X ◁ (β_ Y D).inv) ≫ (α_ X Y D).inv ≫
        (β_ X Y).hom ▷ D ≫ (α_ Y X D).hom ≫
        Y ◁ ((β_ X D).hom ≫ e) ≫ (ρ_ Y).hom := by
      rw [← braiding_naturality_left, ← whisker_exchange]; monoidal
    _ = f ▷ (D ⊗ Y) ≫ (α_ X D Y).inv ≫ (β_ X D).hom ▷ Y ≫ (α_ D X Y).hom ≫
        D ◁ (β_ X Y).hom ≫ ((α_ D Y X).inv ≫ (β_ Y D).inv ▷ X ≫
          (α_ Y D X).hom ≫ Y ◁ e ≫ (ρ_ Y).hom) := by
      simp only [Category.assoc] at h
      rw [Category.assoc, ← reassoc_of% h]; monoidal
    _ = _ := by rw [← Pivotal.whiskerLeft_braiding_comp_cap]; monoidal

/-- Place the outgoing cup between the incoming legs, cross both pairs of
strands and close the incoming pair using the ribbon cap. -/
def loopArc (f : X ⟶ X) (e : D ⊗ X ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ B) : X ⊗ D ⟶ Y ⊗ B :=
  X ◁ ((λ_ D).inv ≫ n ▷ D ≫ (α_ Y B D).hom) ≫ (α_ X Y (B ⊗ D)).inv ≫
    ((β_ X Y).hom ⊗ₘ (β_ B D).hom) ≫ (α_ Y X (D ⊗ B)).hom ≫
      Y ◁ ((α_ X D B).inv ≫ (f ▷ D ≫ (β_ X D).hom ≫ e) ▷ B ≫ (λ_ B).hom)

/-- The cap after the incoming pair has been rotated. -/
def loopCap (e : D ⊗ X ⟶ 𝟙_ C) (Y : C) : (D ⊗ X) ⊗ Y ⟶ Y :=
  (α_ D X Y).hom ≫ D ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
    (α_ D X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom

theorem loopArc_eq (f : X ⟶ X) (e : D ⊗ X ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ Y ⊗ B) :
    loopArc f e n = (ρ_ (X ⊗ D)).inv ≫ (X ⊗ D) ◁ n ≫ (α_ (X ⊗ D) Y B).inv ≫
      ((f ▷ D ≫ (β_ X D).hom) ▷ Y ≫ loopCap e Y) ▷ B := by
  unfold loopArc loopCap
  rw [tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((λ_ D).inv ≫ n ▷ D ≫ (α_ Y B D).hom ≫ Y ◁ (β_ B D).hom) ⊗≫
        (β_ X Y).hom ▷ (D ⊗ B) ⊗≫ Y ◁ (f ▷ D ≫ (β_ X D).hom ≫ e) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = (ρ_ (X ⊗ D)).inv ≫ (X ⊗ D) ◁ n ≫ (α_ (X ⊗ D) Y B).inv ≫
        ((α_ X D Y).hom ≫ X ◁ (β_ Y D).inv ≫ (α_ X Y D).inv ≫ (β_ X Y).hom ▷ D ≫
         (α_ Y X D).hom ≫ Y ◁ (f ▷ D ≫ (β_ X D).hom ≫ e) ≫ (ρ_ Y).hom) ▷ B := by
      rw [slideCup]; monoidal
    _ = _ := by rw [crossCap]; monoidal

private theorem loopCap_natural {Y' : C} (e : D ⊗ X ⟶ 𝟙_ C) (a : Y ⟶ Y') :
    (D ⊗ X) ◁ a ≫ loopCap e Y' = loopCap e Y ≫ a := by
  unfold loopCap
  calc
    _ = 𝟙 _ ⊗≫ D ◁ (X ◁ a ≫ (β_ X Y').hom ≫ (β_ Y' X).hom) ⊗≫ e ▷ Y' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D ◁ ((β_ X Y).hom ≫ (β_ Y X).hom) ⊗≫
        ((D ⊗ X) ◁ a ≫ e ▷ Y') ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right_assoc, braiding_naturality_left]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem loopArc_natural {Y' B' : C} (f : X ⟶ X) (e : D ⊗ X ⟶ 𝟙_ C)
    (n : 𝟙_ C ⟶ Y ⊗ B) (a : Y ⟶ Y') (b : B ⟶ B') :
    loopArc f e (n ≫ (a ⊗ₘ b)) = loopArc f e n ≫ (a ⊗ₘ b) := by
  rw [loopArc_eq, loopArc_eq, MonoidalCategory.tensorHom_def]
  let c := f ▷ D ≫ (β_ X D).hom
  calc
    _ = 𝟙 _ ⊗≫ (X ⊗ D) ◁ n ⊗≫ ((X ⊗ D) ◁ a) ▷ B ⊗≫
        (((X ⊗ D) ⊗ Y') ◁ b ≫ (c ▷ Y' ≫ loopCap e Y') ▷ B') ⊗≫ 𝟙 _ := by
      dsimp [c]; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ D) ◁ n ⊗≫
        (((X ⊗ D) ◁ a ≫ c ▷ Y') ≫ loopCap e Y') ▷ B ⊗≫ Y' ◁ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [whisker_exchange, Category.assoc, loopCap_natural]
      dsimp [c]; monoidal

end Arcs

section Bend

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Open the outgoing pair in order, using the right dual of the
representative as the outgoing label. -/
def loopBend (U Z Y B : C) [ExactPairing Z Y] [ExactPairing Y B] :
    (U ⊗ (Y ⊗ Z) ⟶ 𝟙_ C) ≃ₗ[k] (U ⟶ Y ⊗ B) :=
  Linear.homCongr k (α_ U Y Z).symm (Iso.refl _) ≪≫ₗ
    tensorRightHomLinearEquiv k (U ⊗ Y) Z Y (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (Iso.refl _) (λ_ Y) ≪≫ₗ tensorRightHomLinearEquiv k U Y B Y

theorem loopBend_symm (U Z Y B : C) [ExactPairing Z Y] [ExactPairing Y B]
    (g : U ⊗ Y ⟶ Y) :
    (loopBend k U Z Y B).symm (tensorRightHomEquiv U Y B Y g) =
      (α_ U Y Z).inv ≫ g ▷ Z ≫ ε_ Z Y := by
  change (loopBend k U Z Y B).symm (tensorRightHomLinearEquiv k U Y B Y g) = _
  simp only [loopBend, LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
  change ((α_ U Y Z).inv ≫ (tensorRightHomEquiv (U ⊗ Y) Z Y (𝟙_ C)).symm
    (𝟙 _ ≫ g ≫ (λ_ Y).inv) ≫ 𝟙 _) = _
  dsimp [tensorRightHomEquiv]
  monoidal

variable [BraidedCategory C] {U X D Z Y B : C} [ExactPairing Z Y] [ExactPairing Y B]

theorem loopBend_arc (f : X ⟶ X) (e : D ⊗ X ⟶ 𝟙_ C) (x : U ⟶ X ⊗ D) :
    loopBend k U Z Y B ((α_ U Y Z).inv ≫
      ((x ≫ f ▷ D ≫ (β_ X D).hom) ▷ Y ≫ loopCap e Y) ▷ Z ≫ ε_ Z Y) =
        x ≫ loopArc f e (η_ Y B) := by
  rw [loopArc_eq]
  have h : x ≫ (ρ_ (X ⊗ D)).inv ≫ (X ⊗ D) ◁ η_ Y B ≫ (α_ (X ⊗ D) Y B).inv ≫
      ((f ▷ D ≫ (β_ X D).hom) ▷ Y ≫ loopCap e Y) ▷ B =
      tensorRightHomEquiv U Y B Y ((x ≫ f ▷ D ≫ (β_ X D).hom) ▷ Y ≫ loopCap e Y) := by
    dsimp [tensorRightHomEquiv]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    monoidal
  rw [h, ← loopBend_symm k U Z Y B, LinearEquiv.apply_symm_apply]

end Bend


universe u
open FusionCenter Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "H" => handleObject (C := C) k
local notation "d" => ribbonSimpleDimensionOver k r

omit [IsAlgClosed k] [Fintype L] in
theorem loopBend_pairing {U X : C} (x : U ⟶ X ⊗ (Xᘁ : C)) (Z : C) :
    loopBend k U Z (Zᘁ : C) ((Zᘁ : C)ᘁ : C)
      ((x ≫ r.θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ▷ ((Zᘁ : C) ⊗ Z) ≫
        TensorCategory.rightCoendPairingTangle X Z) =
      x ≫ loopArc (r.θ.hom.app X) (ε_ X (Xᘁ)) (η_ (Zᘁ : C) ((Zᘁ : C)ᘁ)) := by
  rw [← loopBend_arc (Z := Z) k]
  congr 1
  unfold loopCap TensorCategory.rightCoendPairingTangle
  rw [MonoidalCategory.tensorHom_def]
  monoidal

/-- The linked cut in coordinates with the primal label first. The outgoing
labels run through the dual representatives. -/
def loopExchange (hm : r.IsModular k) (δ : kˣ) (U : C) :
    (U ⟶ H) ≃ₗ[k] ((j : L) → U ⟶ (j.repᘁ : C) ⊗ ((j.repᘁ : C)ᘁ : C)) :=
  linkedCut k r hm U ≪≫ₗ seamForms k U ≪≫ₗ
    LinearEquiv.piCongrRight (fun j : L =>
      loopBend k U j.rep (j.repᘁ : C) ((j.repᘁ : C)ᘁ : C) ≪≫ₗ
        LinearEquiv.smulOfUnit (Units.mk0 (d j / (δ : k))
          (div_ne_zero (ribbonSimpleDimensionOver_ne_zero k r j) δ.ne_zero)))

/-- Turn the incoming primal leg to the convention of the right coend. -/
def loopRotation (X : C) : X ⊗ (Xᘁ : C) ≅ (Xᘁ : C) ⊗ X :=
  whiskerRightIso (r.θ.app X) (Xᘁ : C) ≪≫ β_ X (Xᘁ : C)

theorem loopExchange_entry (hm : r.IsModular k) (δ : kˣ) {U X : C}
    (x : U ⟶ X ⊗ (Xᘁ : C)) (j : L) :
    loopExchange k r hm δ U (x ≫ (loopRotation k r X).hom ≫ handleLeg k X) j =
      (d j / (δ : k)) • (x ≫ loopArc (r.θ.hom.app X) (ε_ X (Xᘁ))
        (η_ (j.repᘁ : C) ((j.repᘁ : C)ᘁ))) := by
  simp only [loopExchange, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    seamForms_apply, linkedCut_apply, loopRotation, Iso.trans_hom, Category.assoc]
  have h := loopBend_pairing k r x j.rep
  rw [← (handlePairing_spec k).2 X j.rep, ← Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp] at h
  simp only [tensorHom_def', Category.assoc] at h
  rw [← h]
  rfl

/-- The S-move between the two full systems of simple channels.
The basis on the second cut is labelled by the right duals. -/
def loopChannels (hm : r.IsModular k) (δ : kˣ) (U : C) :
    ((i : L) → U ⟶ i.rep ⊗ (i.repᘁ : C)) ≃ₗ[k]
      ((j : L) → U ⟶ (j.repᘁ : C) ⊗ ((j.repᘁ : C)ᘁ : C)) :=
  LinearEquiv.piCongrRight (fun i : L =>
    Linear.homCongr k (Iso.refl U) (loopRotation k r i.rep)) ≪≫ₗ
      (seamCoordinates k U).symm ≪≫ₗ loopExchange k r hm δ U

theorem loopChannels_apply (hm : r.IsModular k) (δ : kˣ) {U : C}
    (x : (i : L) → U ⟶ i.rep ⊗ (i.repᘁ : C)) (j : L) :
    loopChannels k r hm δ U x j =
      (d j / (δ : k)) • ∑ i : L, x i ≫ loopArc (r.θ.hom.app i.rep) (ε_ i.rep (i.repᘁ))
        (η_ (j.repᘁ : C) ((j.repᘁ : C)ᘁ)) := by
  let y := fun i : L => x i ≫ (loopRotation k r i.rep).hom
  have he : (seamCoordinates k U).symm y =
      ∑ i : L, x i ≫ (loopRotation k r i.rep).hom ≫ handleLeg k i.rep := by
    change (𝟙 U ≫ biproduct.lift y ≫ (seamIso k).inv) = _
    rw [Category.id_comp, biproduct.lift_eq, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [handleLeg, seamLeg_simple, Category.assoc]
    exact Category.assoc _ _ _
  have hx : LinearEquiv.piCongrRight (fun i : L =>
      Linear.homCongr k (Iso.refl U) (loopRotation k r i.rep)) x = y := by
    funext i
    simp only [LinearEquiv.piCongrRight_apply, Linear.homCongr_apply, Iso.refl_inv,
      Category.id_comp, y]
  rw [loopChannels, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hx, he,
    map_sum, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => loopExchange_entry k r hm δ (x i) j

/-- Passage from the chosen simple representatives to the right dual
representatives transports both legs of the cup. -/
def dualChannels (U : C) :
    ((i : L) → U ⟶ i.rep ⊗ (i.repᘁ : C)) ≃ₗ[k]
      ((j : L) → U ⟶ (j.repᘁ : C) ⊗ ((j.repᘁ : C)ᘁ : C)) :=
  (LinearEquiv.piCongrLeft k (fun i : L => U ⟶ i.rep ⊗ (i.repᘁ : C))
    ((fusionDualClass_involutive (C := C) k).toPerm _)).symm ≪≫ₗ
  LinearEquiv.piCongrRight fun j : L =>
    Linear.homCongr k (Iso.refl U) (fusionDualClassRepIso k j ⊗ᵢ
      (ExactPairing.rightMateIso (fusionDualClassRepIso k j) :
        ((fusionDualClass k j).repᘁ : C) ≅ ((j.repᘁ : C)ᘁ : C)))

/-- The S operator in the same system of simple representatives
on both cuts. Both the braids and the cap are determined by the ribbon data. -/
def punctureS (hm : r.IsModular k) (δ : kˣ) (U : C) :
    ((i : L) → U ⟶ i.rep ⊗ (i.repᘁ : C)) ≃ₗ[k] ((i : L) → U ⟶ i.rep ⊗ (i.repᘁ : C)) :=
  loopChannels k r hm δ U ≪≫ₗ (dualChannels k U).symm

theorem punctureS_apply (hm : r.IsModular k) (δ : kˣ) {U : C}
    (x : (i : L) → U ⟶ i.rep ⊗ (i.repᘁ : C)) (j : L) :
    punctureS k r hm δ U x j =
      (d j / (δ : k)) • ∑ i : L, x i ≫ loopArc (r.θ.hom.app i.rep) (ε_ i.rep (i.repᘁ))
        (η_ j.rep (j.repᘁ)) := by
  suffices h : punctureS k r hm δ U x = fun j : L =>
      (d j / (δ : k)) • ∑ i : L, x i ≫ loopArc (r.θ.hom.app i.rep) (ε_ i.rep (i.repᘁ))
        (η_ j.rep (j.repᘁ)) from congrFun h j
  apply (dualChannels k U).injective
  rw [punctureS, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  funext a
  rw [loopChannels_apply]
  let e := fusionDualClassRepIso k a
  let b : ((fusionDualClass k a).repᘁ : C) ≅ ((a.repᘁ : C)ᘁ : C) :=
    ExactPairing.rightMateIso e
  simp only [dualChannels, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, LinearEquiv.piCongrLeft,
    LinearEquiv.symm_symm, tensorIso_hom]
  change _ = ((d (fusionDualClass k a) / (δ : k)) •
    ∑ i : L, x i ≫ loopArc (r.θ.hom.app i.rep) (ε_ i.rep (i.repᘁ))
      (η_ (fusionDualClass k a).rep ((fusionDualClass k a).repᘁ))) ≫ (e.hom ⊗ₘ b.hom)
  rw [ribbonSimpleDimension_dual_over, Linear.smul_comp, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, ← loopArc_natural, ExactPairing.coevaluation_comp_rightMateIso]

open scoped DirectSum

/-- A three-boundary word with a trailing tensor unit, before sewing. -/
abbrev loopWordSpace (V X : C) := 𝟙_ C ⟶ V ⊗ (X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C))

/-- The explicit map on words, leaving the old boundary untouched. -/
def loopWord (V X Y : C) : V ⊗ (X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C)) ⟶ V ⊗ (Y ⊗ ((Yᘁ : C) ⊗ 𝟙_ C)) :=
  V ◁ (X ◁ (ρ_ (Xᘁ : C)).hom ≫ loopArc (r.θ.hom.app X) (ε_ X (Xᘁ)) (η_ Y (Yᘁ)) ≫
    Y ◁ (ρ_ (Yᘁ : C)).inv)

/-- Close the remaining boundary and restore the final tensor unit. -/
def closeWord (V X : C) :
    ((Vᘁ : C) ⊗ 𝟙_ C ⟶ X ⊗ (Xᘁ : C)) ≃ₗ[k] loopWordSpace k V X :=
  tensorLeftHomLinearEquiv k (𝟙_ C) V (Vᘁ : C) (X ⊗ (Xᘁ : C)) ≪≫ₗ
    Linear.homCongr k (Iso.refl _) (whiskerLeftIso V (whiskerLeftIso X (ρ_ (Xᘁ : C)).symm))

omit [IsAlgClosed k] [Fintype L] in
theorem closeWord_arc (V X Y : C) (x : (Vᘁ : C) ⊗ 𝟙_ C ⟶ X ⊗ (Xᘁ : C)) :
    closeWord k V Y (x ≫ loopArc (r.θ.hom.app X) (ε_ X (Xᘁ)) (η_ Y (Yᘁ))) =
      closeWord k V X x ≫ loopWord k r V X Y := by
  simp only [closeWord, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp, whiskerLeftIso_hom, Iso.symm_hom, loopWord]
  change tensorLeftHomEquiv _ _ _ _ (x ≫ _) ≫ _ =
    (tensorLeftHomEquiv _ _ _ _ x ≫ _) ≫ _
  rw [tensorLeftHomEquiv_naturality, Category.assoc, Category.assoc,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← Category.assoc (X ◁ _), ← whiskerLeft_comp]
  simp

local notation "W" => (fun (V : C) (i : SimpleClass C) => loopWordSpace k V (SimpleClass.rep i))

def wordS (hm : r.IsModular k) (δ : kˣ) (V : C) :
    (⨁ i : L, W V i) ≃ₗ[k] (⨁ i : L, W V i) :=
  let E := (DirectSum.linearEquivFunOnFintype k _ (W V)) ≪≫ₗ
    LinearEquiv.piCongrRight (fun i : L => (closeWord k V i.rep).symm)
  E ≪≫ₗ punctureS k r hm δ ((Vᘁ : C) ⊗ 𝟙_ C) ≪≫ₗ E.symm

theorem wordS_single (hm : r.IsModular k) (δ : kˣ) (V : C) (i j : L) (x : W V i) :
    wordS k r hm δ V (DirectSum.lof k _ (W V) i x) j =
      (d j / (δ : k)) • (x ≫ loopWord k r V i.rep j.rep) := by
  simp only [wordS, LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_lof,
    LinearEquiv.symm_trans_apply, LinearEquiv.piCongrRight_symm, LinearEquiv.symm_symm]
  change closeWord k V j.rep (punctureS k r hm δ _ _ j) = _
  rw [punctureS_apply, Finset.sum_eq_single i]
  · simp only [LinearEquiv.piCongrRight_apply, Pi.single_eq_same, map_smul, closeWord_arc,
      LinearEquiv.apply_symm_apply]
  · intro b _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- One square root of the global dimension gives the S-moves for all
punctures. The entry at a single incoming summand is the two-crossing
loop, weighted by the outgoing dimension divided by the rank. -/
theorem exists_wordS (hm : r.IsModular k) :
    ∃ δ : kˣ, (δ : k) ^ 2 = (∑ i : L, d i ^ 2) ∧
      ∀ V : C, ∃ S : (⨁ i : L, W V i) ≃ₗ[k] (⨁ i : L, W V i),
        ∀ (i j : L) (x : W V i), S (DirectSum.lof k _ (W V) i x) j =
          (d j / (δ : k)) • (x ≫ loopWord k r V i.rep j.rep) := by
  obtain ⟨δ,hδ,-⟩ := exists_linkedExchange k r hm
  exact ⟨δ,hδ,fun V => ⟨wordS k r hm δ V, wordS_single k r hm δ V⟩⟩

/-- Relabelling the uncut boundary commutes with the S-move, including
for nonsimple labels and noninvertible maps. -/
theorem wordS_natural (hm : r.IsModular k) (δ : kˣ) {V V' : C} (a : V ⟶ V')
    (x : ⨁ i : L, W V i) :
    let m : (⨁ i : L, W V i) →ₗ[k] (⨁ i : L, W V' i) :=
      DirectSum.lmap fun i : L =>
        Linear.rightComp k (𝟙_ C) (a ▷ (i.rep ⊗ ((i.repᘁ : C) ⊗ 𝟙_ C)))
    wordS k r hm δ V' (m x) = m (wordS k r hm δ V x) := by
  intro m
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | of i z =>
    rw [← DirectSum.lof_eq_of k]
    apply DFinsupp.ext
    intro j
    dsimp only [m]
    rw [DirectSum.lmap_lof, wordS_single, DirectSum.lmap_apply, wordS_single]
    simp only [Linear.rightComp_apply, Category.assoc, Linear.smul_comp, loopWord, whisker_exchange]

end CatLib.ModularFunctor
