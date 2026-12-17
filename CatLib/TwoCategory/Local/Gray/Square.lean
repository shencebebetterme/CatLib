/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:46:01 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Identity

/-! # Pasting squares for module maps

Stacking compares a composite 1-cell with the composite of two
comparisons. Pasting two adjacent columns respects stacking. This is
the middle-four interchange in the bicategory of the ambient wires.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B]

namespace Square
open Crossing

variable {U V W U' V' W' U'' V'' W'' : B}
  {f : U ⟶ U'} {g : V ⟶ V'} {j : W ⟶ W'} {f' : U' ⟶ U''} {g' : V' ⟶ V''} {j' : W' ⟶ W''}
  {p : U ⟶ V} {p' : U' ⟶ V'} {p'' : U'' ⟶ V''}
  {q : V ⟶ W} {q' : V' ⟶ W'} {q'' : V'' ⟶ W''}
  (u : f ≫ p' ≅ p ≫ g) (v : f' ≫ p'' ≅ p' ≫ g')
  (x : g ≫ q' ≅ q ≫ j) (y : g' ≫ q'' ≅ q' ≫ j')

/-- Stack two 2-isomorphisms along a common horizontal side. -/
def stack : (f ≫ f') ≫ p'' ≅ p ≫ g ≫ g' :=
  α_ _ _ _ ≪≫ whiskerLeftIso f v ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso u g' ≪≫ α_ _ _ _

set_option maxHeartbeats 2000000 in
/-- Interchange for two rows of squares. -/
theorem interchange :
    paste (stack u v) (stack x y) = stack (paste u x) (paste v y) := by
  apply Iso.ext
  have e := whisker_exchange u.hom y.hom
  unfold paste stack
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ f ◁ v.hom ▷ q'' ⊗≫ (u.hom ▷ (g' ≫ q'') ≫ (p ≫ g) ◁ y.hom) ⊗≫
          p ◁ x.hom ▷ j' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← e]; bicategory

/-- Stacked squares respect a 2-cell on their horizontal sides if each
of the two squares respects it. -/
theorem natural {r : U ⟶ V} {r' : U' ⟶ V'} {r'' : U'' ⟶ V''}
    (s : f ≫ r' ≅ r ≫ g) (t : f' ≫ r'' ≅ r' ≫ g')
    (a : p ≅ r) (a' : p' ≅ r') (a'' : p'' ≅ r'')
    (h : u ≪≫ whiskerRightIso a g = whiskerLeftIso f a' ≪≫ s)
    (k : v ≪≫ whiskerRightIso a' g' = whiskerLeftIso f' a'' ≪≫ t) :
    stack u v ≪≫ whiskerRightIso a (g ≫ g') =
      whiskerLeftIso (f ≫ f') a'' ≪≫ stack s t := by
  apply Iso.ext
  unfold stack
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have l := congrArg Iso.hom h
  have m := congrArg Iso.hom k
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at l m
  calc
    _ = 𝟙 _ ⊗≫ f ◁ v.hom ⊗≫ (u.hom ≫ a.hom ▷ g) ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (v.hom ≫ a'.hom ▷ g') ⊗≫ s.hom ▷ g' ⊗≫ 𝟙 _ := by
      rw [l]
      bicategory
    _ = _ := by rw [m]; bicategory

variable {a : U ⟶ U'} {d : V ⟶ V'} {e : W ⟶ W'}

/-- Change the vertical edges by specified invertible 2-cells. -/
def change (i : a ≅ f) (j : d ≅ g) : a ≫ p' ≅ p ≫ d :=
  whiskerRightIso i p' ≪≫ u ≪≫ whiskerLeftIso p j.symm

/-- Changes along the shared edge cancel in a pasted square. -/
theorem paste_change (i : a ≅ f) (l : d ≅ g) (r : e ≅ j) :
    paste (change u i l) (change x l r) = change (paste u x) i r := by
  apply Iso.ext
  unfold change paste
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ i.hom ▷ p' ▷ q' ⊗≫ u.hom ▷ q' ⊗≫ p ◁ (l.inv ≫ l.hom) ▷ q' ⊗≫
      p ◁ x.hom ⊗≫ p ◁ q ◁ r.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [l.inv_hom_id]; bicategory

/-- Naturality of a 2-cell is preserved by changing the vertical edges. -/
theorem change_natural {r : U ⟶ V} {r' : U' ⟶ V'} (s : f ≫ r' ≅ r ≫ g)
    (i : a ≅ f) (l : d ≅ g) (t : p ≅ r) (t' : p' ≅ r')
    (h : u ≪≫ whiskerRightIso t g = whiskerLeftIso f t' ≪≫ s) :
    change u i l ≪≫ whiskerRightIso t d =
      whiskerLeftIso a t' ≪≫ change s i l := by
  apply Iso.ext
  have k := congrArg Iso.hom h
  unfold change
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at k ⊢
  simp only [Category.assoc]
  rw [whisker_exchange t.hom l.inv, ← Category.assoc u.hom, k, Category.assoc,
    ← Category.assoc (a ◁ t'.hom), whisker_exchange, Category.assoc]

/-- A pseudonaturality square on a composite is a stacked square with
its vertical edges changed by the two pseudofunctor compositors. -/
theorem naturality_stack {C : Type*} [Bicategory C] {F H : C ⥤ᵖ B}
    (w : Pseudofunctor.StrongTrans F H) {X Y Z : C} (s : X ⟶ Y) (t : Y ⟶ Z) :
    w.naturality (s ≫ t) =
      change (stack (w.naturality s) (w.naturality t)) (F.mapComp s t) (H.mapComp s t) := by
  apply Iso.ext
  rw [← cancel_mono (w.app X ◁ (H.mapComp s t).hom), w.naturality_comp]
  simp only [change, stack, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_inv_hom, Category.comp_id]

end Square
end CatLib.TwoCategory.Gray
