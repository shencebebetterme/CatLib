/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:02:52 +08:00
-/
module

public import CatLib.TwoCategory.Center.Composition
public import CatLib.TwoCategory.Gray.Braided.Crossing

/-! # Transgression and the center crossing

The 1-cell exchanging central objects carries the commutator of the
first scalar cocycle with the label of the second object. In particular,
a central label alone does not determine a half-braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {G K : Type*} [Group G] [AddCommGroup K]
local notation "C" => Z₁ G K
local notation "T" => gray (I := Unit) (G := G) (K := K) (L := Central (MonoidHom.id G))
local notation "Ω" => Central (MonoidHom.id G)

theorem commute (w : Ω) (a : G) : w.val * a = a * w.val := w.property a

/-- The scalar attached to crossing a central label past a test arrow. -/
def commutator (X : C) (w : Ω) (a : G) : K :=
  X.cell () () () a w.val - X.cell () () () w.val a

theorem commutator_mul (X : C) (w : Ω) (a b : G) :
    commutator X w (a * b) = commutator X w a + commutator X w b := by
  have h := X.pentagon () () () () a w.val b
  have k := X.pentagon () () () () w.val a b
  rw [commute w b] at h
  rw [commute w a] at k
  unfold commutator
  linear_combination (norm := abel) X.pentagon () () () () a b w.val + k - h

theorem commutator_product (X : C) (y z : Ω) (a : G) :
    commutator X (y * z) a = commutator X y a + commutator X z a := by
  have h := X.pentagon () () () () y.val a z.val
  have k := X.pentagon () () () () y.val z.val a
  rw [commute y a] at h
  rw [commute z a] at k
  unfold commutator
  change X.cell () () () a (y.val * z.val) - X.cell () () () (y.val * z.val) a = _
  linear_combination (norm := abel) -X.pentagon () () () () a y.val z.val - k + h

theorem commutator_invariant {X Y : C} (f : X ⟶ Y) (w : Ω) (a : G) :
    commutator X w a = commutator Y w a := by
  have h := f.square () () () w.val a
  rw [commute w a] at h
  unfold commutator
  linear_combination (norm := abel) f.square () () () a w.val - h

/-- The central half-braiding, equipped with its compatibility with every test object. -/
def cross (X Y : C) : product X Y ⟶ product Y X where
  point := Subtype.ext (commute X.label Y.label.val)
  cmp _ _ a := commutator X Y.label a
  unit _ := by rw [commutator, X.left, X.right, sub_self]
  square i j k a b := by
    rw [commutator_mul]
    dsimp [product]
    abel

theorem cross_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    pairMap f g ≫ cross X' Y' = cross X Y ≫ pairMap g f := by
  apply Gauge.ext
  funext i j a
  change f.cmp i j a + g.cmp i j a + commutator X' Y'.label a =
    commutator X Y.label a + (g.cmp i j a + f.cmp i j a)
  rw [g.point, commutator_invariant f]
  abel

/-- Pseudonaturality uses the comparison of the first arrow at the second label. -/
def positive : Gray.Crossing T where
  app x := cross x.1 x.2
  naturality {x y} f := scalarIso (cross_natural f.1 f.2) (f.1.cmp () () x.2.label.val)
  naturality_naturality {x y} {f g} a := by
    apply Change.ext
    funext i
    change a.1.app i + a.2.app i + g.1.cmp () () x.2.label.val =
      f.1.cmp () () x.2.label.val + (a.2.app i + a.1.app i)
    simp only [gauge_eq a.1]
    abel
  naturality_id _ := by
    apply Change.ext
    funext
    change (0 : K) + (0 + 0 + 0) = 0 + (0 + 0)
    simp
  naturality_comp {x y z} f g := by
    apply Change.ext
    funext
    change f.1.cmp () () x.2.label.val + g.1.cmp () () x.2.label.val + (0 + 0 + 0) =
      0 + (0 + (g.1.cmp () () y.2.label.val + (0 + (f.1.cmp () () x.2.label.val + 0))))
    rw [f.2.point]
    abel

/-- Slide the inverse past a pair of arrows. -/
theorem inverse_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    pairMap f g ≫ Gauge.reverse (cross Y' X') = Gauge.reverse (cross Y X) ≫ pairMap g f := by
  apply Gauge.ext
  funext i j a
  change f.cmp i j a + g.cmp i j a + -commutator Y' X'.label a =
    -commutator Y X.label a + (g.cmp i j a + f.cmp i j a)
  rw [f.point, commutator_invariant g]
  abel

/-- The inverse of the crossing with the two objects exchanged. -/
def negative : Gray.Crossing T where
  app x := Gauge.reverse (cross x.2 x.1)
  naturality {x y} f := scalarIso (inverse_natural f.1 f.2) (-f.2.cmp () () x.1.label.val)
  naturality_naturality {x y} {f g} a := by
    apply Change.ext
    funext i
    change a.1.app i + a.2.app i + -g.2.cmp () () x.1.label.val =
      -f.2.cmp () () x.1.label.val + (a.2.app i + a.1.app i)
    simp only [gauge_eq a.2]
    abel
  naturality_id _ := by
    apply Change.ext
    funext
    change -(0 : K) + (0 + 0 + 0) = 0 + (0 + 0)
    simp
  naturality_comp {x y z} f g := by
    apply Change.ext
    funext
    change -(f.2.cmp () () x.1.label.val + g.2.cmp () () x.1.label.val) + (0 + 0 + 0) =
      0 + (0 + (-g.2.cmp () () y.1.label.val + (0 + (-f.2.cmp () () x.1.label.val + 0))))
    rw [f.1.point]
    abel

/-- The two pseudonatural transformations cancel by explicit modifications. -/
def crossing : Gray.CrossingEquivalence T where
  forward := positive
  backward := negative
  cancel := {
    cell := fun _ _ => Change.zeroIso (Gauge.ext (by funext; exact add_neg_cancel _))
    natural := fun {_ _ y _} f _ => by
      apply Iso.ext
      apply Change.ext
      funext
      change (0 : K) + (0 + 0) =
        (0 + (f.cmp () () y.label.val + (0 + (-f.cmp () () y.label.val + 0)))) + 0
      simp }
  cancelRev := {
    cell := fun _ _ => Change.zeroIso (Gauge.ext (by funext; exact neg_add_cancel _))
    natural := fun {x _ _ _} _ g => by
      apply Iso.ext
      apply Change.ext
      funext
      change (0 : K) + (0 + 0) =
        (0 + (-g.cmp () () x.label.val + (0 + (g.cmp () () x.label.val + 0)))) + 0
      simp }

end CatLib.TwoCategory.HigherCenter
