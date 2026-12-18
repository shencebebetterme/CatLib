/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:04:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Uniform polynomial identities for the inverse double braiding -/

@[expose] public section
noncomputable section
namespace CatLib.BraidingPeriod
open CategoryTheory Category MonoidalCategory Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive]

def transport {X : C} {Y : D} (i : Y ≅ F.obj X) : End X →+* End Y where
  toFun f := .of (i.hom ≫ F.map f.asHom ≫ i.inv)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
  map_mul' a b := by ext; simp

theorem transport_injective [F.Faithful] {X : C} {Y : D} (i : Y ≅ F.obj X) :
    Function.Injective (transport F i) := by
  intro x y h
  apply End.ext
  apply F.map_injective
  exact (cancel_epi i.hom).mp ((cancel_mono i.inv).mp (by
    rw [assoc, assoc]
    exact congrArg End.asHom h))

variable [MonoidalCategory C] [MonoidalCategory D]
section
variable [BraidedCategory C] [BraidedCategory D]

def crossing (X Y : C) : End (X ⊗ Y) := .of (doubleBraiding X Y).inv

/-- The ordinary period is the case m = 1. A uniform nilpotence index m
allows the same test to be used for quasi-exponents. -/
def Holds (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
    (n m : ℕ) : Prop := ∀ X Y : C, (crossing X Y ^ n - 1)^m = 0

variable [F.Braided]

theorem transport_crossing (X Y : C) :
    transport F (μIso F X Y) (crossing X Y) = crossing (F.obj X) (F.obj Y) := by
  apply End.ext
  apply (cancel_mono (doubleBraiding (F.obj X) (F.obj Y)).hom).mp
  change ((μIso F X Y).hom ≫ F.map (doubleBraiding X Y).inv ≫ (μIso F X Y).inv) ≫ _ =
    (doubleBraiding _ _).inv ≫ _
  have e : (μIso F X Y).inv ≫ (doubleBraiding (F.obj X) (F.obj Y)).hom =
      F.map (doubleBraiding X Y).hom ≫ (μIso F X Y).inv := by
    simp [doubleBraiding, Functor.map_braiding]
  rw [Iso.inv_hom_id, assoc, assoc, e, ← assoc (F.map _), ← F.map_comp, Iso.inv_hom_id,
    F.map_id, id_comp, Iso.hom_inv_id]

theorem reflect [F.Faithful] {n m : ℕ} (h : Holds D n m) : Holds C n m := by
  intro X Y
  apply transport_injective F (μIso F X Y)
  rw [map_pow, map_sub, map_one, map_pow, transport_crossing, map_zero, h]

end

open Limits
variable [HasBinaryProducts (Center C)] [HasBinaryProducts (Center D)]
    [Preadditive (Center C)] [Preadditive (Center D)]

omit [Preadditive C] [Preadditive D] [F.Additive] in
theorem center_iff [F.Monoidal] [F.IsEquivalence] (n m : ℕ) :
    Holds (Center C) n m ↔ Holds (Center D) n m := by
  let G := FusionCenter.mapEquivalence F
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let := F.asEquivalence.inverseMonoidal
  let L := FusionCenter.mapEquivalence F.asEquivalence.inverse
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  exact ⟨reflect L, reflect G⟩

end CatLib.BraidingPeriod
