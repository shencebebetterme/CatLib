/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:34:59 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Schauenburg's equivalence with the center of bimodules

The chosen inverse takes the actual equalizer of the coaction and unit
insertion. Its map on morphisms is characterized by the inclusion.
The forward braided structure is independent of descent.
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

variable (A)
variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]
variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]
variable (m : MiddleMono A)
local notation "F" => inductionFunctor A
local notation "H" => fullyFaithful A m
local notation "e" => comparison A m

/-- Descent with the coinvariant object as the chosen preimage. -/
def descentFunctor : Center (Modules A) ⥤ Center C where
  obj P := descend P m
  map {P Q} u := (H).preimage (((e) P).hom ≫ u ≫ ((e) Q).inv)
  map_id P := (H).map_injective (by simp)
  map_comp {P Q R} u v := (H).map_injective (by simp)

local notation "D" => descentFunctor A m

variable {P Q : Center (Modules A)}

@[reassoc] theorem comparison_natural (u : P ⟶ Q) :
    (F).map ((D).map u) ≫ ((e) Q).hom = ((e) P).hom ≫ u := by
  change (F).map ((H).preimage _) ≫ _ = _
  rw [Functor.FullyFaithful.map_preimage, assoc, assoc, Iso.inv_hom_id, comp_id]

/-- Descent restricts each bimodule morphism to the coinvariants. -/
@[reassoc] theorem descent_map (u : P ⟶ Q) :
    ((D).map u).f ≫ inclusion Q = inclusion P ≫ u.f.hom := by
  have h := generator A (descend P m) ≫=
    congrArg (fun g => g.f.hom) (comparison_natural A m u)
  change generator A (descend P m) ≫ ((F).map ((D).map u)).f.hom ≫ ((e) Q).hom.f.hom =
    generator A (descend P m) ≫ ((e) P).hom.f.hom ≫ u.f.hom at h
  erw [map_generator_assoc, comparison_generator, comparison_generator_assoc] at h
  exact h

/-- Induction followed by descent on a central object. -/
def recovery (Z : Center C) : Z ≅ (D).obj ((F).obj Z) :=
  (H).preimageIso ((e) ((F).obj Z)).symm

@[reassoc] theorem map_recovery (Z : Center C) :
    (F).map (recovery A m Z).hom = ((e) ((F).obj Z)).inv :=
  (H).map_preimage _

theorem recovery_natural {Z W : Center C} (f : Z ⟶ W) :
    f ≫ (recovery A m W).hom = (recovery A m Z).hom ≫ (D).map ((F).map f) := by
  apply (H).map_injective
  apply (cancel_mono ((e) ((F).obj W)).hom).mp
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, assoc,
    map_recovery, Iso.inv_hom_id, comp_id, assoc, comparison_natural,
    map_recovery, Iso.inv_hom_id_assoc]

/-- The center of the base is braided equivalent to the center of
the category of internal bimodules over the algebra. The hypotheses
are faithful flatness on the two sides and the monomorphism of a
unit insertion between arbitrary objects. -/
def equivalence : BraidedEquivalence (Center C) (Center (Modules A)) where
  equiv := {
    functor := (F)
    inverse := (D)
    unitIso := NatIso.ofComponents (recovery A m) (fun f => recovery_natural A m f)
    counitIso := NatIso.ofComponents (e) (fun f => comparison_natural A m f)
    functor_unitIso_comp := fun Z => by
      change (F).map (recovery A m Z).hom ≫ ((e) ((F).obj Z)).hom = _
      rw [map_recovery, Iso.inv_hom_id] }
  braided := braided A

end CatLib.BimoduleCenter
