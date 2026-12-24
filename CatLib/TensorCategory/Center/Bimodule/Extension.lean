/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:28:46 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Presentation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Extending morphisms between generators of central bimodules

The two free extensions agree by centrality at the algebra. On a
tensor product with any bimodule, centrality of the extension can be
tested on the same generators.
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

namespace Presents
variable {Z W : Center C} {P Q : Center (Modules A)} {i : Z.1 ⟶ P.1.X} {j : W.1 ⟶ Q.1.X}
  (h : Presents Z P i) (k : Presents W Q j)

include h in
theorem ext {f g : P ⟶ Q} (e : i ≫ f.f.hom = i ≫ g.f.hom) : f = g := by
  let := h.free
  apply Center.ext
  apply Bimod.Hom.ext
  apply (cancel_epi (rightLift P.1 i)).mp
  rw [rightLift_map, rightLift_map, e]

variable (f : Z ⟶ W)

/-- Extend a map by the free right actions. -/
def extension (h : Presents Z P i) (j : W.1 ⟶ Q.1.X) (f : Z ⟶ W) : P.1.X ⟶ Q.1.X :=
  let := h.free
  inv (rightLift P.1 i) ≫ f.f ▷ A ≫ rightLift Q.1 j

@[reassoc] theorem extension_right :
    rightLift P.1 i ≫ h.extension (Q := Q) j f = f.f ▷ A ≫ rightLift Q.1 j := by
  let := h.free
  rw [extension, IsIso.hom_inv_id_assoc]

@[reassoc] theorem extension_generator :
    i ≫ h.extension (Q := Q) j f = f.f ≫ j := by
  rw [← rightLift_insert_assoc P.1 i, h.extension_right, reassoc_of% insert_natural,
    rightLift_insert]

include k

@[reassoc] theorem extension_left :
    leftLift A P.1 i ≫ h.extension (Q := Q) j f = A ◁ f.f ≫ leftLift A Q.1 j := by
  apply (cancel_epi (Z.2.β A).hom).mp
  rw [← h.at_algebra_assoc, h.extension_right, k.at_algebra, f.comm_assoc]

omit k in
theorem extension_right_linear :
    P.1.actRight ≫ h.extension (Q := Q) j f =
      h.extension (Q := Q) j f ▷ A ≫ Q.1.actRight := by
  let := h.free
  apply (cancel_epi (rightLift P.1 i ▷ A)).mp
  rw [← rightLift_linear_assoc, h.extension_right, reassoc_of% right_map, rightLift_linear,
    ← comp_whiskerRight_assoc (rightLift P.1 i), h.extension_right, comp_whiskerRight, assoc]

theorem extension_left_linear :
    P.1.actLeft ≫ h.extension (Q := Q) j f =
      A ◁ h.extension (Q := Q) j f ≫ Q.1.actLeft := by
  let := h.free_left
  apply (cancel_epi (A ◁ leftLift A P.1 i)).mp
  rw [← reassoc_of% leftLift_linear, h.extension_left k, ← whiskerLeft_comp_assoc,
    h.extension_left k, whiskerLeft_comp, assoc, ← leftLift_linear]
  rw [freeLeft, assoc, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    freeLeft, assoc]

def extendModule (h : Presents Z P i) (k : Presents W Q j) (f : Z ⟶ W) : P.1 ⟶ Q.1 where
  hom := h.extension (Q := Q) j f
  left_act_hom := h.extension_left_linear k f
  right_act_hom := h.extension_right_linear f

end Presents

section
variable {X Y : C} {M N : Modules A} {i : X ⟶ M.X} {j : Y ⟶ N.X}
  {u : M ⟶ N} {f : X ⟶ Y} (e : i ≫ u.hom = f ≫ j) (R : Modules A)
include e

@[reassoc] theorem front_generator_map :
    front M i R ≫ (u ▷ R).hom = f ▷ R.X ≫ front N j R := by
  rw [front, assoc, q_first, ← comp_whiskerRight_assoc, e, comp_whiskerRight, assoc, front]

@[reassoc] theorem back_generator_map :
    back M i R ≫ (R ◁ u).hom = R.X ◁ f ≫ back N j R := by
  rw [back, assoc, q_second, ← whiskerLeft_comp_assoc, e, whiskerLeft_comp, assoc, back]

end

namespace Presents
variable {Z W : Center C} {P Q : Center (Modules A)} {i : Z.1 ⟶ P.1.X} {j : W.1 ⟶ Q.1.X}
  (h : Presents Z P i) (k : Presents W Q j)

variable (f : Z ⟶ W)

@[reassoc] theorem extendModule_generator :
    i ≫ (h.extendModule k f).hom = f.f ≫ j := h.extension_generator f

include h k in
theorem central {u : P.1 ⟶ Q.1} (e : i ≫ u.hom = f.f ≫ j) (N : Modules A) :
    u ▷ N ≫ (Q.2.β N).hom = (P.2.β N).hom ≫ N ◁ u := by
  let := h.free
  apply Bimod.Hom.ext
  change (u ▷ N).hom ≫ swap Q N = swap P N ≫ (N ◁ u).hom
  apply (cancel_epi (front P.1 i N)).mp
  rw [front_generator_map_assoc e, k.crossing, f.comm_assoc, ← assoc (front P.1 i N), h.crossing,
    assoc, back_generator_map e]

/-- Extend a central morphism from the generators. -/
def lift : P ⟶ Q where
  f := h.extendModule k f
  comm := h.central k f (h.extendModule_generator k f)

@[reassoc] theorem lift_generator :
    i ≫ (h.lift k f).f.hom = f.f ≫ j := h.extension_generator f

/-- Two presentations of the same central object give isomorphic
central bimodules. -/
def iso (h : Presents Z P i) {j : Z.1 ⟶ Q.1.X} (k : Presents Z Q j) : P ≅ Q where
  hom := h.lift k (𝟙 Z)
  inv := k.lift h (𝟙 Z)
  hom_inv_id := by
    apply h.ext
    change i ≫ _ ≫ _ = i ≫ 𝟙 _
    rw [lift_generator_assoc, lift_generator, Center.id_f, id_comp, id_comp, comp_id]
  inv_hom_id := by
    apply k.ext
    change j ≫ _ ≫ _ = j ≫ 𝟙 _
    rw [lift_generator_assoc, lift_generator, Center.id_f, id_comp, id_comp, comp_id]

end Presents

end CatLib.BimoduleCenter
