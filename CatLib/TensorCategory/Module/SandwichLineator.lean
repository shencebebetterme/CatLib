/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:02:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.DeligneLineator
public import CatLib.TensorCategory.Module.HochschildEnveloping
public import CatLib.TensorCategory.Module.RegularBimoduleCenter
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Restricting simultaneous tensor actions to a bimodule structure

The pure pair `(X,Y)` acts by `(X ⊗ m) ⊗ Y`. An associative lineator for
these pairs yields compatible left and right lineators, by specializing to
`(X,1)` and `(1,Y)`. Their composite recovers the original lineator.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {F : C ⥤ C}
local notation "A" => C × Cᴹᵒᵖ

/-- Coherent passage through the simultaneous left and right actions. -/
structure SandwichLineator (F : C ⥤ C) where
  iso (P : A) (m : C) : sandwich P (F.obj m) ≅ F.obj (sandwich P m)
  left {P Q : A} (f : P ⟶ Q) (m : C) :
    ((f.1 ▷ F.obj m) ⊗ₘ f.2.unmop) ≫ (iso Q m).hom =
      (iso P m).hom ≫ F.map ((f.1 ▷ m) ⊗ₘ f.2.unmop)
  right (P : A) {m n : C} (g : m ⟶ n) :
    (P.1 ◁ F.map g) ▷ P.2.unmop ≫ (iso P n).hom =
      (iso P m).hom ≫ F.map ((P.1 ◁ g) ▷ P.2.unmop)
  assoc (P Q : A) (m : C) :
    (iso (P ⊗ Q) m).hom ≫ F.map (sandwichAssoc P Q m).hom =
      (sandwichAssoc P Q (F.obj m)).hom ≫ (P.1 ◁ (iso Q m).hom) ▷ P.2.unmop ≫
        (iso P (sandwich Q m)).hom

namespace SandwichLineator

variable (d : SandwichLineator F)

/-- Change coordinates on a pure action by a specified family of isomorphisms. -/
def adapt (P : A) {L : C → C} (a : ∀ m, sandwich P m ≅ L m) (m : C) : L (F.obj m) ≅ F.obj (L m) :=
  (a (F.obj m)).symm ≪≫ d.iso P m ≪≫ F.mapIso (a m)

@[reassoc] theorem adapt_comm (P : A) {L : C → C} (a : ∀ m, sandwich P m ≅ L m) (m : C) :
    (a (F.obj m)).hom ≫ (d.adapt P a m).hom = (d.iso P m).hom ≫ F.map (a m).hom := by
  simp [adapt]

/-- Compare a pair of successive actions with a single one. This one diagram
specializes to the two associativity laws and the two mixed composites. -/
theorem combine {P Q S : A} (f : P ⊗ Q ⟶ S) [IsIso f.1] [IsIso f.2.unmop] (L : C ⥤ C) {R H : C → C}
    (a : ∀ m, sandwich P m ≅ L.obj m) (b : ∀ m, sandwich Q m ≅ R m)
    (c : ∀ m, sandwich S m ≅ H m) (t : ∀ m, H m ⟶ L.obj (R m))
    (nat : ∀ {m n} (g : m ⟶ n),
      (P.1 ◁ g) ▷ P.2.unmop ≫ (a n).hom = (a m).hom ≫ L.map g)
    (eq : ∀ m, ((f.1 ▷ m) ⊗ₘ f.2.unmop) ≫ (c m).hom ≫ t m =
      (sandwichAssoc P Q m).hom ≫ (P.1 ◁ (b m).hom) ▷ P.2.unmop ≫ (a (R m)).hom)
    (m : C) :
    (d.adapt S c m).hom ≫ F.map (t m) =
      t (F.obj m) ≫ L.map (d.adapt Q b m).hom ≫ (d.adapt P a (R m)).hom := by
  apply (cancel_epi (c (F.obj m)).hom).mp
  apply (cancel_epi ((f.1 ▷ F.obj m) ⊗ₘ f.2.unmop)).mp
  rw [adapt_comm_assoc, ← Category.assoc, d.left, Category.assoc,
    ← F.map_comp, ← F.map_comp, eq, F.map_comp, ← Category.assoc, d.assoc,
    reassoc_of% eq]
  simp only [Category.assoc, ← reassoc_of% nat]
  rw [← comp_whiskerRight_assoc _ _ _, ← MonoidalCategory.whiskerLeft_comp, adapt_comm,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, adapt_comm,
    ← Category.assoc ((P.1 ◁ F.map _) ▷ P.2.unmop), d.right,
    Category.assoc, ← F.map_comp]

abbrev lPair (X : C) : A := (X, mop (𝟙_ C))
abbrev rPair (Y : C) : A := (𝟙_ C, mop Y)

def lIso (X m : C) : sandwich (lPair X) m ≅ X ⊗ m := ρ_ _
def rIso (Y m : C) : sandwich (rPair Y) m ≅ m ⊗ Y := whiskerRightIso (λ_ m) Y

/-- Restrict to pairs of the form `(X,1)`. -/
def l (X m : C) := d.adapt (lPair X) (L := fun m => X ⊗ m) (lIso X) m

/-- Restrict to pairs of the form `(1,Y)`. -/
def r (Y m : C) := d.adapt (rPair Y) (L := fun m => m ⊗ Y) (rIso Y) m

theorem l_nat (X : C) {m n : C} (g : m ⟶ n) :
    ((lPair X).1 ◁ g) ▷ (lPair X).2.unmop ≫ (lIso X n).hom =
      (lIso X m).hom ≫ (tensorLeft X).map g := rightUnitor_naturality _

theorem r_nat (Y : C) {m n : C} (g : m ⟶ n) :
    ((rPair Y).1 ◁ g) ▷ (rPair Y).2.unmop ≫ (rIso Y n).hom =
      (rIso Y m).hom ≫ (tensorRight Y).map g := by
  change ((𝟙_ C) ◁ g) ▷ Y ≫ (λ_ n).hom ▷ Y = (λ_ m).hom ▷ Y ≫ g ▷ Y
  monoidal

theorem adapt_natural {P Q : A} (f : P ⟶ Q) {L R : C → C}
    (a : ∀ m, sandwich P m ≅ L m) (b : ∀ m, sandwich Q m ≅ R m)
    (g : ∀ m, L m ⟶ R m)
    (eq : ∀ m, ((f.1 ▷ m) ⊗ₘ f.2.unmop) ≫ (b m).hom = (a m).hom ≫ g m)
    (m : C) :
    g (F.obj m) ≫ (d.adapt Q b m).hom = (d.adapt P a m).hom ≫ F.map (g m) := by
  apply (cancel_epi (a _).hom).mp
  rw [← Category.assoc, ← eq, Category.assoc, adapt_comm, ← Category.assoc,
    d.left, Category.assoc, ← F.map_comp, eq, F.map_comp, adapt_comm_assoc]

theorem adapt_obj {P : A} (L : C ⥤ C) (a : ∀ m, sandwich P m ≅ L.obj m)
    (nat : ∀ {m n} (g : m ⟶ n),
      (P.1 ◁ g) ▷ P.2.unmop ≫ (a n).hom = (a m).hom ≫ L.map g)
    {m n : C} (f : m ⟶ n) :
    L.map (F.map f) ≫ (d.adapt P a n).hom = (d.adapt P a m).hom ≫ F.map (L.map f) := by
  apply (cancel_epi (a _).hom).mp
  rw [← Category.assoc, ← nat, Category.assoc, adapt_comm, ← Category.assoc,
    d.right, Category.assoc, ← F.map_comp, nat, F.map_comp, adapt_comm_assoc]

theorem left_assoc (X Y m : C) :
    (d.l (X ⊗ Y) m).hom ≫ F.map (α_ X Y m).hom =
      (α_ X Y (F.obj m)).hom ≫ X ◁ (d.l Y m).hom ≫ (d.l X (Y ⊗ m)).hom := by
  refine d.combine (P := lPair X) (Q := lPair Y) (S := lPair (X ⊗ Y))
    (𝟙 (X ⊗ Y) ×ₘ (λ_ (𝟙_ C)).hom.mop)
    (tensorLeft X) (R := fun m => Y ⊗ m) (H := fun m => (X ⊗ Y) ⊗ m)
    (lIso X) (lIso Y) (lIso _) (fun m => (α_ X Y m).hom) (l_nat X) ?_ m
  intro n
  simp only [sandwichAssoc, lIso, lPair, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Quiver.Hom.unmop_mop]
  monoidal

theorem right_assoc (Y Z m : C) :
    (d.r (Z ⊗ Y) m).hom ≫ F.map (α_ m Z Y).inv =
      (α_ (F.obj m) Z Y).inv ≫ (d.r Z m).hom ▷ Y ≫ (d.r Y (m ⊗ Z)).hom := by
  refine d.combine (P := rPair Y) (Q := rPair Z) (S := rPair (Z ⊗ Y))
    ((λ_ (𝟙_ C)).hom ×ₘ (𝟙 (Z ⊗ Y)).mop)
    (tensorRight Y) (R := fun m => m ⊗ Z) (H := fun m => m ⊗ (Z ⊗ Y))
    (rIso Y) (rIso Z) (rIso _) (fun m => (α_ m Z Y).inv) (r_nat Y) ?_ m
  intro n
  simp only [sandwichAssoc, rIso, rPair, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Quiver.Hom.unmop_mop]
  monoidal

theorem left_right (X Y m : C) :
    (d.iso (X, mop Y) m).hom ≫ F.map (α_ X m Y).hom =
      (α_ X (F.obj m) Y).hom ≫ X ◁ (d.r Y m).hom ≫ (d.l X (m ⊗ Y)).hom := by
  have eq := d.combine (P := lPair X) (Q := rPair Y) (S := (X, mop Y))
    ((ρ_ X).hom ×ₘ (ρ_ Y).hom.mop)
    (tensorLeft X) (R := fun m => m ⊗ Y) (H := fun m => (X ⊗ m) ⊗ Y)
    (lIso X) (rIso Y) (fun _ => Iso.refl _) (fun m => (α_ X m Y).hom) (l_nat X) (by
      intro n
      simp only [sandwichAssoc, lIso, lPair, rIso, rPair, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Quiver.Hom.unmop_mop]
      monoidal) m
  simpa [adapt, l, r] using eq

theorem right_left (X Y m : C) :
    (d.iso (X, mop Y) m).hom = (d.l X m).hom ▷ Y ≫ (d.r Y (X ⊗ m)).hom := by
  have eq := d.combine (P := rPair Y) (Q := lPair X) (S := (X, mop Y))
    ((λ_ X).hom ×ₘ (λ_ Y).hom.mop)
    (tensorRight Y) (R := fun m => X ⊗ m) (H := fun m => (X ⊗ m) ⊗ Y)
    (rIso Y) (lIso X) (fun _ => Iso.refl _) (fun m => 𝟙 _) (r_nat Y) (by
      intro n
      simp only [sandwichAssoc, lIso, lPair, rIso, rPair, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Quiver.Hom.unmop_mop]
      monoidal) m
  simpa [adapt, l, r] using eq

/-- The induced left module functor. -/
def leftFunctor : ModuleFunctor C C C :=
  ModuleFunctor.ofLineator (F := F) d.l (by
    intro X Y f m
    refine d.adapt_natural (P := lPair X) (Q := lPair Y)
      (f ×ₘ (𝟙 (𝟙_ C)).mop) (L := fun m => X ⊗ m) (R := fun m => Y ⊗ m)
      (lIso X) (lIso Y) (fun m => f ▷ m) ?_ m
    intro n
    change ((f ▷ n) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ _
    monoidal) (fun X _ _ f => d.adapt_obj (tensorLeft X) (lIso X) (l_nat X) f) d.left_assoc

/-- The induced right module functor. -/
def rightFunctor : ModuleFunctor Cᴹᵒᵖ C C :=
  ModuleFunctor.ofLineator (F := F) (fun Y => d.r Y.unmop) (by
    intro X Y f m
    refine d.adapt_natural (P := rPair X.unmop) (Q := rPair Y.unmop)
      (𝟙 (𝟙_ C) ×ₘ f) (L := fun m => m ⊗ X.unmop) (R := fun m => m ⊗ Y.unmop)
      (rIso X.unmop) (rIso Y.unmop) (fun m => m ◁ f.unmop) ?_ m
    intro n
    change ((𝟙 (𝟙_ C) ▷ n) ⊗ₘ f.unmop) ≫ (λ_ n).hom ▷ Y.unmop =
      (λ_ n).hom ▷ X.unmop ≫ n ◁ f.unmop
    monoidal) (fun Y _ _ f => d.adapt_obj (tensorRight Y.unmop) (rIso Y.unmop)
      (r_nat Y.unmop) f) (fun Y Z => d.right_assoc Y.unmop Z.unmop)

/-- A lineator for the pure enveloping action recovers both actions and
the interchange between them. -/
def bimodule : BimoduleFunctor C C C C where
  toModuleFunctor := d.leftFunctor
  rightLinear := d.rightFunctor.linear
  interchange X m Y := by
    change (α_ X (F.obj m) Y).inv ≫ (d.l X m).hom ▷ Y ≫ (d.r Y (X ⊗ m)).hom =
      X ◁ (d.r Y m).hom ≫ (d.l X (m ⊗ Y)).hom ≫ F.map (α_ X m Y).inv
    rw [← d.right_left]
    apply (cancel_epi (α_ X (F.obj m) Y).hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc _ (d.l X (m ⊗ Y)).hom,
      ← Category.assoc, ← d.left_right]
    simp

end SandwichLineator
end CatLib.InternalHochschild
