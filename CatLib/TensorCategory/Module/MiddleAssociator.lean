/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:47:18 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.TensorCategory.Module.LineatorHom

/-! # Middle associators for bimodule categories

The lineator for right translation is the inverse middle associator.
Its pentagon for the left action makes right translation a module
functor. The other pentagon does the same for left translation over
the reversed monoidal category. Both unit diagrams therefore follow
from associativity, independently of linearity or any finiteness.

This compares the two pentagons of EGNO, Definition 7.1.7, with
the unit diagrams of Douglas–Schommer-Pries–Snyder, Definition 2.2.6.
The two sides and the module category may lie in independent universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCategory
open CategoryTheory Category MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

private theorem turn {A : Type*} [Category* A] {a b c d : A} (p : a ≅ c) (q : b ≅ d)
    (f : a ⟶ b) (g : c ⟶ d) :
    f ≫ q.hom = p.hom ≫ g ↔ p.inv ≫ f = g ≫ q.inv :=
  ⟨fun h => by simpa using p.inv ≫= h =≫ q.inv,
    fun h => by simpa using p.hom ≫= h =≫ q.hom⟩

variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M]

local notation "L" => MonoidalLeftAction.actionLeft M
local notation "R" => MonoidalRightAction.actionRight M

private theorem right_pentagon_iff
    (e : ∀ (X : C) (m : M) (Y : D), (X ⊙ₗ m) ⊙ᵣ Y ≅ X ⊙ₗ (m ⊙ᵣ Y))
    (X : C) (m : M) (Y Z : D) :
    (e X m (Y ⊗ Z)).hom ≫ (X ⊴ₗ (αᵣ m Y Z).hom) =
      (αᵣ (X ⊙ₗ m) Y Z).hom ≫ ((e X m Y).hom ⊵ᵣ Z) ≫ (e X (m ⊙ᵣ Y) Z).hom ↔
    (e X (m ⊙ᵣ Y) Z).inv ≫ ((e X m Y).inv ⊵ᵣ Z) ≫ (αᵣ (X ⊙ₗ m) Y Z).inv =
      X ⊴ₗ (αᵣ m Y Z).inv ≫ (e X m (Y ⊗ Z)).inv := by
  let u := e X m (Y ⊗ Z) ≪≫ (L X).mapIso (αᵣ m Y Z)
  let v := αᵣ (X ⊙ₗ m) Y Z ≪≫ ((R Z).mapIso (e X m Y) ≪≫ e X (m ⊙ᵣ Y) Z)
  change u.hom = v.hom ↔ _ = _
  rw [← Category.assoc]
  change u.hom = v.hom ↔ v.inv = u.inv
  rw [Iso.inv_eq_inv,eq_comm]

/-- The middle associator in the direction from a left-then-right
action to a right-then-left action. -/
abbrev middleAssocIso [BimoduleCategory C D M] (X : C) (m : M) (Y : D) :
    (X ⊙ₗ m) ⊙ᵣ Y ≅ X ⊙ₗ (m ⊙ᵣ Y) :=
  (μₗIso (R Y) X m).symm

section

variable
    (e : ∀ (X : C) (m : M) (Y : D), (X ⊙ₗ m) ⊙ᵣ Y ≅ X ⊙ₗ (m ⊙ᵣ Y))
    (nat : ∀ {X X' : C} {m m' : M} {Y Y' : D} (f : X ⟶ X') (g : m ⟶ m') (h : Y ⟶ Y'),
      ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (e X' m' Y').hom = (e X m Y).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)))
    (left : ∀ (X X' : C) (m : M) (Y : D),
      ((αₗ X X' m).hom ⊵ᵣ Y) ≫ (e X (X' ⊙ₗ m) Y).hom ≫ (X ⊴ₗ (e X' m Y).hom) =
        (e (X ⊗ X') m Y).hom ≫ (αₗ X X' (m ⊙ᵣ Y)).hom)
    (right : ∀ (X : C) (m : M) (Y Z : D),
      (e X m (Y ⊗ Z)).hom ≫ (X ⊴ₗ (αᵣ m Y Z).hom) =
        (αᵣ (X ⊙ₗ m) Y Z).hom ≫ ((e X m Y).hom ⊵ᵣ Z) ≫ (e X (m ⊙ᵣ Y) Z).hom)

/-- Construct a bimodule category from one natural middle associator
and its two pentagons. No unit diagrams are required. -/
@[instance_reducible] def ofMiddleAssoc :
    BimoduleCategory C D M where
  translation Y := ModuleLineator.ofTensorHom (R Y) (fun X m => (e X m Y).symm)
    (fun {X X'} f m => by
      symm
      apply (turn (e X m Y) (e X' m Y) ((f ⊵ₗ m) ⊵ᵣ Y) (f ⊵ₗ (m ⊙ᵣ Y))).mp
      simpa using nat f (𝟙 m) (𝟙 Y))
    (fun X {m m'} g => by
      symm
      apply (turn (e X m Y) (e X m' Y) ((X ⊴ₗ g) ⊵ᵣ Y) (X ⊴ₗ (g ⊵ᵣ Y))).mp
      simpa using nat (𝟙 X) g (𝟙 Y))
    (fun X X' m => by
      exact (turn (e (X ⊗ X') m Y)
        (e X (X' ⊙ₗ m) Y ≪≫ (L X).mapIso (e X' m Y))
        ((αₗ X X' m).hom ⊵ᵣ Y) (αₗ X X' (m ⊙ᵣ Y)).hom).mp (left X X' m Y))
  naturality {Y Z} h X m := by
    apply (turn (e X m Y) (e X m Z) ((X ⊙ₗ m) ⊴ᵣ h) (X ⊴ₗ (m ⊴ᵣ h))).mp
    simpa using nat (𝟙 X) (𝟙 m) h
  tensor X m Y Z := by exact (right_pentagon_iff e X m Y Z).mp (right X m Y Z)
  unit X m := by
    let : (L X).RightLinear D := ModuleLineator.ofRightTensorHom (L X) (e X)
      (fun m {_ _} h => by simpa using! nat (𝟙 X) (𝟙 m) h)
      (fun {_ _} g Y => by simpa using! nat (𝟙 X) g (𝟙 Y)) (right X)
    have h : (ρᵣ[D] (X ⊙ₗ m)).hom = (e X m (𝟙_ D)).hom ≫ (X ⊴ₗ (ρᵣ[D] m).hom) :=
      Functor.LaxRightLinear.μᵣ_unitality (C := D) (L X) m
    rw [h]
    exact (e X m (𝟙_ D)).inv_hom_id_assoc _

/-- Reading back the middle associator gives the supplied isomorphism. -/
@[simp] theorem middleAssocIso_ofMiddleAssoc (X : C) (m : M) (Y : D) :
    (letI := ofMiddleAssoc e nat left right; middleAssocIso X m Y) = e X m Y := by
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  rfl

end

/-- Naturality in the three variables follows from the individual squares. -/
theorem middle_naturality_of_separate
    (e : ∀ (X : C) (m : M) (Y : D), (X ⊙ₗ m) ⊙ᵣ Y ≅ X ⊙ₗ (m ⊙ᵣ Y))
    (l : ∀ {X X' : C} (f : X ⟶ X') (m : M) (Y : D),
      (f ⊵ₗ m) ⊵ᵣ Y ≫ (e X' m Y).hom = (e X m Y).hom ≫ f ⊵ₗ (m ⊙ᵣ Y))
    (c : ∀ (X : C) {m m' : M} (g : m ⟶ m') (Y : D),
      (X ⊴ₗ g) ⊵ᵣ Y ≫ (e X m' Y).hom = (e X m Y).hom ≫ X ⊴ₗ (g ⊵ᵣ Y))
    (r : ∀ (X : C) (m : M) {Y Y' : D} (h : Y ⟶ Y'),
      (X ⊙ₗ m) ⊴ᵣ h ≫ (e X m Y').hom = (e X m Y).hom ≫ X ⊴ₗ (m ⊴ᵣ h))
    {X X' : C} {m m' : M} {Y Y' : D}
    (f : X ⟶ X') (g : m ⟶ m') (h : Y ⟶ Y') :
    ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (e X' m' Y').hom = (e X m Y).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)) := by
  simp only [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
    MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    assoc, r X' m' h, reassoc_of% c X' g Y, reassoc_of% l f m Y]

section

variable [BimoduleCategory C D M]

theorem middle_naturality_left {X X' : C} (f : X ⟶ X') (m : M) (Y : D) :
    (f ⊵ₗ m) ⊵ᵣ Y ≫ (middleAssocIso X' m Y).hom =
      (middleAssocIso X m Y).hom ≫ f ⊵ₗ (m ⊙ᵣ Y) :=
  δₗ_naturality_left (MonoidalRightAction.actionRight M Y) f m

theorem middle_naturality_mid (X : C) {m m' : M} (g : m ⟶ m') (Y : D) :
    (X ⊴ₗ g) ⊵ᵣ Y ≫ (middleAssocIso X m' Y).hom =
      (middleAssocIso X m Y).hom ≫ X ⊴ₗ (g ⊵ᵣ Y) :=
  δₗ_naturality_right (MonoidalRightAction.actionRight M Y) X g

theorem middle_naturality_right (X : C) (m : M) {Y Y' : D} (h : Y ⟶ Y') :
    (X ⊙ₗ m) ⊴ᵣ h ≫ (middleAssocIso X m Y').hom =
      (middleAssocIso X m Y).hom ≫ X ⊴ₗ (m ⊴ᵣ h) :=
  (turn (middleAssocIso X m Y) (middleAssocIso X m Y')
    ((X ⊙ₗ m) ⊴ᵣ h) (X ⊴ₗ (m ⊴ᵣ h))).mpr (BimoduleCategory.naturality h X m)

theorem middleAssocIso_hom_naturality {X X' : C} {m m' : M} {Y Y' : D}
    (f : X ⟶ X') (g : m ⟶ m') (h : Y ⟶ Y') :
    ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (middleAssocIso X' m' Y').hom =
      (middleAssocIso X m Y).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)) :=
  middle_naturality_of_separate middleAssocIso middle_naturality_left
    middle_naturality_mid middle_naturality_right f g h

theorem pentagon_left (X X' : C) (m : M) (Y : D) :
    ((αₗ X X' m).hom ⊵ᵣ Y) ≫ (middleAssocIso X (X' ⊙ₗ m) Y).hom ≫
      (X ⊴ₗ (middleAssocIso X' m Y).hom) =
        (middleAssocIso (X ⊗ X') m Y).hom ≫ (αₗ X X' (m ⊙ᵣ Y)).hom :=
  (δₗ_associativity (R Y) X X' m).symm

theorem pentagon_right (X : C) (m : M) (Y Z : D) :
    (middleAssocIso X m (Y ⊗ Z)).hom ≫ (X ⊴ₗ (αᵣ m Y Z).hom) =
      (αᵣ (X ⊙ₗ m) Y Z).hom ≫ ((middleAssocIso X m Y).hom ⊵ᵣ Z) ≫
        (middleAssocIso X (m ⊙ᵣ Y) Z).hom :=
  (right_pentagon_iff middleAssocIso X m Y Z).mpr (BimoduleCategory.tensor X m Y Z)

theorem triangle_left (m : M) (Y : D) :
    (middleAssocIso (𝟙_ C) m Y).hom ≫ (λₗ (m ⊙ᵣ Y)).hom = (λₗ m).hom ⊵ᵣ Y :=
  δₗ_unitality_hom (C := C) (R Y) m

theorem triangle_right (X : C) (m : M) :
    (middleAssocIso X m (𝟙_ D)).hom ≫ (X ⊴ₗ (ρᵣ m).hom) = (ρᵣ (X ⊙ₗ m)).hom := by
  rw [← BimoduleCategory.unit X m (D := D)]
  exact (middleAssocIso X m (𝟙_ D)).hom_inv_id_assoc _

end

/-- The interchange is the only data needed to identify two bimodule
structures on fixed actions. -/
theorem ext {b b' : BimoduleCategory C D M}
    (eq : ∀ (X : C) (m : M) (Y : D),
      (letI := b; middleAssocIso X m Y) = (letI := b'; middleAssocIso X m Y)) :
    b = b' := by
  obtain @⟨t,_,_,_⟩ := b
  obtain @⟨t',_,_,_⟩ := b'
  have h : t = t' := by
    funext Y
    have g : ∀ (X : C) (m : M),
        (letI := t Y; μₗIso (R Y) X m) = (letI := t' Y; μₗIso (R Y) X m) :=
      fun X m => congrArg Iso.symm (eq X m Y)
    generalize t Y = i, t' Y = j at g ⊢
    obtain @⟨⟨p,_,_,_,_⟩,⟨q,_,_,_,_⟩,_,_⟩ := i
    obtain @⟨⟨p',_,_,_,_⟩,⟨q',_,_,_,_⟩,_,_⟩ := j
    have hp : p = p' := funext fun X => funext fun m => congrArg Iso.hom (g X m)
    have hq : q = q' := funext fun X => funext fun m => congrArg Iso.inv (g X m)
    cases hp
    cases hq
    rfl
  cases h
  rfl

/-- The middle associator and its pentagons recover the entire action
compatibility, including the two unit coherences. -/
theorem ofMiddleAssoc_middleAssocIso (b : BimoduleCategory C D M) :
    ofMiddleAssoc (C := C) (D := D) (M := M) middleAssocIso
      middleAssocIso_hom_naturality pentagon_left pentagon_right = b :=
  ext (fun X m Y => middleAssocIso_ofMiddleAssoc _ _ _ _ X m Y)

end CatLib.BimoduleCategory
