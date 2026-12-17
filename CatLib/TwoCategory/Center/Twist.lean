/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:48:25 +08:00
-/
module

public import CatLib.TwoCategory.Biequivalence
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-! # Scalar coherence on a translation category

The objects of the indexing category are `i : I`, and an arrow
`i ⟶ j` has a label `a : G`. Composition multiplies labels in diagram
order. A normalized scalar compositor on this category is a 2-cocycle.
Its transformations have comparison 1-cochains and their modifications
have 0-cochains. A discrete parameter `L` records the underlying object
or the underlying equivariant map in the two center constructions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

/-- A normalized scalar compositor. The pentagon compares pasting
first at `(a,b)` with pasting first at `(b,c)`. -/
@[ext] structure Twist (I G K L : Type*) [Monoid G] [AddCommGroup K] where
  label : L
  cell : I → I → I → G → G → K
  left (i j : I) (a : G) : cell i i j 1 a = 0
  right (i j : I) (a : G) : cell i j j a 1 = 0
  pentagon (i j k l : I) (a b c : G) :
    cell i j k a b + cell i k l (a * b) c = cell j k l b c + cell i j l a (b * c)

variable {I J S L M N G H K : Type*} [Monoid G] [Monoid H] [AddCommGroup K]
variable {X Y Z W : Twist I G K L}

/-- Compatibility of a comparison with a binary composite. -/
@[ext] structure Gauge (X Y : Twist I G K L) where
  point : X.label = Y.label
  cmp : I → I → G → K
  unit (i : I) : cmp i i 1 = 0
  square (i j k : I) (a b : G) :
    X.cell i j k a b + cmp i k (a * b) =
      cmp i j a + cmp j k b + Y.cell i j k a b

instance : Quiver (Twist I G K L) where Hom := Gauge

/-- A modification is a scalar at each object satisfying the naturality square. -/
@[ext] structure Change (f g : X ⟶ Y) where
  app : I → K
  natural (i j : I) (a : G) : f.cmp i j a + app j = app i + g.cmp i j a

namespace Gauge

/-- Compose the comparison cells at each arrow. -/
def comp (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ Z where
  point := f.point.trans g.point
  cmp i j a := f.cmp i j a + g.cmp i j a
  unit i := by rw [f.unit, g.unit, zero_add]
  square i j k a b := by
    linear_combination (norm := abel) f.square i j k a b + g.square i j k a b

/-- Identity comparisons. -/
def identity (X : Twist I G K L) : X ⟶ X where
  point := rfl
  cmp _ _ _ := 0
  unit _ := rfl
  square _ _ _ _ _ := by simp

/-- Reverse every comparison, including the coherence equation. -/
def reverse (f : X ⟶ Y) : Y ⟶ X where
  point := f.point.symm
  cmp i j a := -f.cmp i j a
  unit i := by rw [f.unit, neg_zero]
  square i j k a b := by linear_combination (norm := abel) -f.square i j k a b

end Gauge

instance gaugeCategory : Category (X ⟶ Y) where
  Hom := Change
  id f := ⟨fun _ => 0, fun _ _ _ => by simp⟩
  comp {f g h} s t := ⟨fun i => s.app i + t.app i, fun i j a => by
    linear_combination (norm := abel) s.natural i j a + t.natural i j a⟩
  id_comp _ := Change.ext (funext fun _ => zero_add _)
  comp_id _ := Change.ext (funext fun _ => add_zero _)
  assoc _ _ _ := Change.ext (funext fun _ => add_assoc _ _ _)

namespace Change
variable {f g h : X ⟶ Y}

@[simp] theorem id_app (f : X ⟶ Y) (i : I) : app (𝟙 f) i = 0 := rfl
@[simp] theorem comp_app (s : f ⟶ g) (t : g ⟶ h) (i : I) :
    (s ≫ t).app i = s.app i + t.app i := rfl
@[simp] theorem transport (e : f = g) (i : I) : (eqToHom e).app i = 0 := by subst g; rfl

/-- Every modification has an inverse obtained by negating its components. -/
def iso (s : f ⟶ g) : f ≅ g where
  hom := s
  inv := ⟨fun i => -s.app i, fun i j a => by
    linear_combination (norm := abel) -s.natural i j a⟩
  hom_inv_id := Change.ext (funext fun _ => add_neg_cancel _)
  inv_hom_id := Change.ext (funext fun _ => neg_add_cancel _)

/-- Left whiskering adds the same cochain to both sides. -/
def left (h : W ⟶ X) (s : f ⟶ g) : Gauge.comp h f ⟶ Gauge.comp h g :=
  ⟨s.app, fun i j a => by
    dsimp [Gauge.comp]
    linear_combination (norm := abel) s.natural i j a⟩

/-- Right whiskering. -/
def right (s : f ⟶ g) (h : Y ⟶ Z) : Gauge.comp f h ⟶ Gauge.comp g h :=
  ⟨s.app, fun i j a => by
    dsimp [Gauge.comp]
    linear_combination (norm := abel) s.natural i j a⟩

@[simp] theorem left_app (h : W ⟶ X) (s : f ⟶ g) (i : I) : (left h s).app i = s.app i := rfl
@[simp] theorem right_app (s : f ⟶ g) (h : Y ⟶ Z) (i : I) : (right s h).app i = s.app i := rfl

/-- An equality of gauges has a canonical modification with zero scalar
at every object. Keeping the scalar explicit makes pasting computable. -/
def zeroIso (e : f = g) : f ≅ g where
  hom := ⟨fun _ => 0, fun _ _ _ => by subst g; simp⟩
  inv := ⟨fun _ => 0, fun _ _ _ => by subst g; simp⟩
  hom_inv_id := Change.ext (funext fun _ => zero_add _)
  inv_hom_id := Change.ext (funext fun _ => zero_add _)

@[simp] theorem zeroIso_eq (e : f = g) : zeroIso e = eqToIso e := by
  subst g
  exact Iso.ext rfl

end Change

namespace Gauge

theorem id_comp (f : X ⟶ Y) : comp (identity X) f = f :=
  Gauge.ext (by funext; exact zero_add _)
theorem comp_id (f : X ⟶ Y) : comp f (identity Y) = f :=
  Gauge.ext (by funext; exact add_zero _)
theorem assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    comp (comp f g) h = comp f (comp g h) :=
  Gauge.ext (by funext; exact add_assoc _ _ _)

end Gauge

/-- The bicategory of labeled scalar compositors, comparisons and modifications. -/
instance twistBicategory : Bicategory (Twist I G K L) where
  id := Gauge.identity
  comp := Gauge.comp
  whiskerLeft h _ _ s := Change.left h s
  whiskerRight s h := Change.right s h
  associator f g h := Change.zeroIso (Gauge.assoc f g h)
  leftUnitor f := Change.zeroIso (Gauge.id_comp f)
  rightUnitor f := Change.zeroIso (Gauge.comp_id f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := by apply Change.ext; funext; simp
  comp_whiskerLeft _ _ _ _ _ := by apply Change.ext; funext; simp
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := by apply Change.ext; funext; simp
  whiskerRight_comp _ _ _ := by apply Change.ext; funext; simp
  whisker_assoc _ _ _ _ _ := by apply Change.ext; funext; simp
  whisker_exchange _ _ := Change.ext (funext fun _ => add_comm _ _)
  pentagon _ _ _ _ := by apply Change.ext; funext; simp
  triangle _ _ := by apply Change.ext; funext; simp

instance : Bicategory.Strict (Twist I G K L) where
  id_comp := Gauge.id_comp
  comp_id := Gauge.comp_id
  assoc := Gauge.assoc
  leftUnitor_eqToIso _ := Change.zeroIso_eq _
  rightUnitor_eqToIso _ := Change.zeroIso_eq _
  associator_eqToIso _ _ _ := Change.zeroIso_eq _

/-- Every comparison is an adjoint equivalence. -/
def Gauge.equivalence (f : X ⟶ Y) : Bicategory.Equivalence X Y :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := f) (g := f.reverse)
    (eqToIso (Gauge.ext (by funext; exact (add_neg_cancel _).symm)))
    (eqToIso (Gauge.ext (by funext; exact neg_add_cancel _)))

end CatLib.TwoCategory.HigherCenter
