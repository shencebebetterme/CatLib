/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:30:21 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Extension
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Morphisms on the coinvariants of a central bimodule

Every presentation identifies the given generators with the
coinvariants when left tensoring with the algebra is faithfully flat.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable {P Q : Center (Modules A)}

@[reassoc] theorem swap_map (u : P ⟶ Q) (M : Modules A) :
    (u.f ▷ M).hom ≫ swap Q M = swap P M ≫ (M ◁ u.f).hom :=
  congrArg Bimod.Hom.hom (u.comm M)

@[reassoc] theorem test_map (u : P ⟶ Q) (X : C) :
    u.f.hom ▷ X ≫ test Q X = test P X ≫ A ◁ X ◁ u.f.hom := by
  apply (cancel_mono (evaluate Q.1 (freeBimodUnit A X))).mp
  rw [assoc, test_eval, assoc, ← evaluate_second, test_eval_assoc,
    ← swap_map, q_first_assoc, whisker_exchange_assoc]

@[reassoc] theorem coaction_map (u : P ⟶ Q) :
    u.f.hom ≫ coaction Q = coaction P ≫ A ◁ u.f.hom := by
  rw [coaction, coaction, rightUnitor_inv_naturality_assoc, test_map_assoc,
    ← whiskerLeft_comp, leftUnitor_naturality, whiskerLeft_comp, assoc, assoc]

namespace Presents
variable {Z W : Center C} {P Q : Center (Modules A)} {i : Z.1 ⟶ P.1.X} {j : W.1 ⟶ Q.1.X}
  (h : Presents Z P i) (k : Presents W Q j)

include h in
@[reassoc] theorem coinvariant : i ≫ coaction P = i ≫ insertLeft A P.1.X := by
  rw [coaction, rightUnitor_inv_naturality_assoc, h.on_test_assoc,
    FusionCenter.halfBraiding_unit, assoc, Iso.inv_hom_id_assoc, insertLeft_natural,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

include h in
theorem coinvariant_map (u : P ⟶ Q) :
    (i ≫ u.f.hom) ≫ coaction Q = (i ≫ u.f.hom) ≫ insertLeft A Q.1.X := by
  rw [assoc, coaction_map, h.coinvariant_assoc, insertLeft_natural, assoc]

include h in
theorem whisker_mono (m : MiddleMono A) (X : C) : Mono (X ◁ i) := by
  let := m X Z.1
  let := h.free_left
  have e : Mono (X ◁ insertLeft A Z.1 ≫ X ◁ leftLift A P.1 i) := by infer_instance
  rw [← whiskerLeft_comp, leftLift_insert] at e
  exact e

variable [HasEqualizers C]

/-- The generators land in the fixed object. -/
def toFixed (h : Presents Z P i) : Z.1 ⟶ fixed P :=
  equalizer.lift i h.coinvariant

@[reassoc] theorem toFixed_inclusion :
    h.toFixed ≫ inclusion P = i := equalizer.lift_ι _ _

variable [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

instance toFixed_iso : IsIso h.toFixed := by
  have : IsIso ((tensorLeft A).map h.toFixed) := by
    change IsIso (A ◁ h.toFixed)
    have e : A ◁ h.toFixed ≫ leftLift A P.1 (inclusion P) = leftLift A P.1 i := by
      rw [leftLift, ← whiskerLeft_comp_assoc, toFixed_inclusion, leftLift]
    let := h.free_left
    rw [← IsIso.eq_comp_inv] at e
    rw [e]
    infer_instance
  exact isIso_of_reflects_iso _ (tensorLeft A)

/-- Restrict a morphism of central bimodules to their generators. -/
def restriction (u : P ⟶ Q) : Z.1 ⟶ W.1 :=
  equalizer.lift (i ≫ u.f.hom) (h.coinvariant_map u) ≫ inv k.toFixed

@[reassoc] theorem restriction_generator (u : P ⟶ Q) :
    h.restriction k u ≫ j = i ≫ u.f.hom := by
  have e := IsIso.inv_hom_id_assoc k.toFixed (inclusion Q)
  rw [toFixed_inclusion] at e
  rw [restriction, assoc, e]
  exact equalizer.lift_ι _ _

end Presents

namespace Presents
variable {Z W : Center C} {P Q : Center (Modules A)} {i : Z.1 ⟶ P.1.X} {j : W.1 ⟶ Q.1.X}
  (h : Presents Z P i) (k : Presents W Q j)

include k in
theorem mono [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms] : Mono j := by
  have e : Mono (k.toFixed ≫ inclusion Q) := by infer_instance
  rw [toFixed_inclusion] at e
  exact e

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

include h k in
theorem original_central (mon : ∀ X : C, Mono (X ◁ j)) {u : P ⟶ Q} {f : Z.1 ⟶ W.1}
    (e : f ≫ j = i ≫ u.f.hom) (X : C) :
    f ▷ X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f := by
  let := mon X
  apply (cancel_mono (X ◁ j)).mp
  apply (cancel_mono (insertLeft A (X ⊗ Q.1.X))).mp
  have t := i ▷ X ≫= test_map u X
  rw [← comp_whiskerRight_assoc, ← e, comp_whiskerRight, assoc, k.on_test,
    h.on_test_assoc, insertLeft_natural, ← whiskerLeft_comp_assoc, ← e,
    whiskerLeft_comp, assoc] at t
  simpa only [assoc] using t

/-- A map in the center of bimodules restricts to a map in the base center. -/
def restrict (m : ∀ X : C, Mono (X ◁ j)) (u : P ⟶ Q) : Z ⟶ W where
  f := h.restriction k u
  comm := h.original_central k m (h.restriction_generator k u)

@[reassoc] theorem restrict_generator (m : ∀ X : C, Mono (X ◁ j)) (u : P ⟶ Q) :
    (h.restrict k m u).f ≫ j = i ≫ u.f.hom := h.restriction_generator k u

/-- Extension and restriction are inverse on hom sets. -/
def homEquiv (m : ∀ X : C, Mono (X ◁ j)) : (Z ⟶ W) ≃ (P ⟶ Q) where
  toFun := h.lift k
  invFun := h.restrict k m
  left_inv f := by
    let := k.mono
    apply Center.ext
    apply (cancel_mono j).mp
    rw [restrict_generator, lift_generator]
  right_inv u := h.ext (by rw [lift_generator, restrict_generator])

end Presents

end CatLib.BimoduleCenter
