/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:01 +08:00
-/
module

public import CatLib.TwoCategory.Center.Twist
public import CatLib.TwoCategory.Gray.Monoid

/-! # Tensoring scalar cocycles, comparisons and modifications

Tensor multiplies the object labels and adds coherence terms at every
level. This defines a cubical pseudofunctor. Associativity and both
unit laws hold on the whole pseudofunctor.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {I J S L M N G H K : Type*} [Monoid G] [Monoid H] [AddCommGroup K]
variable {X Y Z W : Twist I G K L}

/-- The coordinate functions determine a pseudofunctor into twists. -/
theorem twist_ext {D : Type*} [Bicategory D] {F G : D ⥤ᵖ Twist I G K L}
    (ob : ∀ x, F.obj x = G.obj x)
    (ar : ∀ {x y} (f : x ⟶ y), (F.map f).cmp = (G.map f).cmp)
    (cell : ∀ {x y} {f g : x ⟶ y} (a : f ⟶ g), (F.map₂ a).app = (G.map₂ a).app)
    (unit : ∀ x, (F.mapId x).hom.app = (G.mapId x).hom.app)
    (comp : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z),
      (F.mapComp f g).hom.app = (G.mapComp f g).hom.app) : F = G := by
  obtain ⟨⟨⟨⟨X, f⟩, s⟩, _, _⟩, i, m, _, _, _, _, _⟩ := F
  obtain ⟨⟨⟨⟨Y, g⟩, t⟩, _, _⟩, j, n, _, _, _, _, _⟩ := G
  obtain rfl : X = Y := funext ob
  obtain rfl : @f = @g := by funext _ _ u; exact Gauge.ext (ar u)
  obtain rfl : @s = @t := by funext _ _ _ _ a; exact Change.ext (cell a)
  obtain rfl : i = j := funext fun x => Iso.ext (Change.ext (unit x))
  obtain rfl : @m = @n := by funext _ _ _ u v; exact Iso.ext (Change.ext (comp u v))
  rfl

/-- A constant modification of equal comparison gauges. -/
def scalarIso {X Y : Twist Unit G K L} {f g : X ⟶ Y} (e : f = g) (k : K) : f ≅ g :=
  Change.iso ⟨fun _ => k, fun i j a => by subst g; exact add_comm _ _⟩

/-- On a one-object presentation, a modification forces equality of gauges. -/
theorem gauge_eq {X Y : Twist Unit G K L} {f g : X ⟶ Y} (m : f ⟶ g) : f = g := by
  apply Gauge.ext
  funext i j a
  cases i
  cases j
  linear_combination (norm := abel) m.natural () () a

variable [Monoid L]

/-- Tensor unit with trivial scalar compositor. -/
def trivial (l : L) : Twist I G K L where
  label := l
  cell _ _ _ _ _ := 0
  left _ _ _ := rfl
  right _ _ _ := rfl
  pentagon _ _ _ _ _ _ _ := rfl

/-- Product of two cocycles. -/
def product (X Y : Twist I G K L) : Twist I G K L where
  label := X.label * Y.label
  cell i j k a b := X.cell i j k a b + Y.cell i j k a b
  left _ _ _ := by rw [X.left, Y.left, zero_add]
  right _ _ _ := by rw [X.right, Y.right, zero_add]
  pentagon i j k l a b c := by
    linear_combination (norm := abel) X.pentagon i j k l a b c + Y.pentagon i j k l a b c

/-- Tensor comparison cochains. -/
def pairMap (f : X ⟶ Y) (g : Z ⟶ W) : product X Z ⟶ product Y W where
  point := congrArg₂ (· * ·) f.point g.point
  cmp i j a := f.cmp i j a + g.cmp i j a
  unit _ := by rw [f.unit, g.unit, zero_add]
  square i j k a b := by
    dsimp [product]
    linear_combination (norm := abel) f.square i j k a b + g.square i j k a b

/-- Tensor modifications. -/
def pairChange {f g : X ⟶ Y} {h k : Z ⟶ W} (s : f ⟶ g) (t : h ⟶ k) :
    pairMap f h ⟶ pairMap g k :=
  ⟨fun i => s.app i + t.app i, fun i j a => by
    dsimp [pairMap]
    linear_combination (norm := abel) s.natural i j a + t.natural i j a⟩

/-- Addition of the scalar coherence gives a tensor pseudofunctor. -/
def tensor : Twist I G K L × Twist I G K L ⥤ᵖ Twist I G K L where
  obj x := product x.1 x.2
  map f := pairMap f.1 f.2
  map₂ s := pairChange s.1 s.2
  map₂_id _ := Change.ext (funext fun _ => zero_add _)
  map₂_comp s t := Change.ext (funext fun i =>
    add_add_add_comm (s.1.app i) (t.1.app i) (s.2.app i) (t.2.app i))
  mapId _ := Change.zeroIso (Gauge.ext (by funext; exact zero_add _))
  mapComp f g := Change.zeroIso (Gauge.ext (by
    funext i j a
    exact add_add_add_comm (f.1.cmp i j a) (g.1.cmp i j a) (f.2.cmp i j a) (g.2.cmp i j a)))
  map₂_whisker_left _ _ _ s := Change.ext (funext fun i =>
    show s.1.app i + s.2.app i = 0 + (s.1.app i + s.2.app i + 0) by simp)
  map₂_whisker_right s _ := Change.ext (funext fun i =>
    show s.1.app i + s.2.app i = 0 + (s.1.app i + s.2.app i + 0) by simp)
  map₂_associator _ _ _ := Change.ext (funext fun _ =>
    show (0 : K) + 0 = 0 + (0 + (0 + (0 + 0))) by simp)
  map₂_left_unitor _ := Change.ext (funext fun _ => show (0 : K) + 0 = 0 + (0 + 0) by simp)
  map₂_right_unitor _ := Change.ext (funext fun _ => show (0 : K) + 0 = 0 + (0 + 0) by simp)

omit [Monoid L] in
private theorem zero_identity {f g : X ⟶ Y} (e : f = g) :
    Gray.IsIdentity (Change.zeroIso e) := ⟨e, Change.zeroIso_eq e⟩

/-- The resulting Gray monoid of twists. -/
def gray : Gray.MonoidStructure (Twist I G K L) where
  unit := trivial 1
  tensor := tensor
  cubical := {
    normal := fun _ => by simp only [tensor]; apply zero_identity
    fst := fun _ _ _ => by simp only [tensor]; apply zero_identity
    snd := fun _ _ _ => by simp only [tensor]; apply zero_identity }
  assoc := twist_ext
    (fun x => Twist.ext (mul_assoc x.1.1.label x.1.2.label x.2.label) (by
      funext i j k a b
      exact add_assoc (x.1.1.cell i j k a b) (x.1.2.cell i j k a b) (x.2.cell i j k a b)))
    (fun f => by funext i j a; exact add_assoc (f.1.1.cmp i j a) (f.1.2.cmp i j a) (f.2.cmp i j a))
    (fun s => funext fun i => add_assoc (s.1.1.app i) (s.1.2.app i) (s.2.app i))
    (fun _ => funext fun _ => show (0 : K) + 0 + 0 + 0 + 0 = (0 + 0 + (0 + 0 + 0 + 0)) + 0 by simp)
    (fun _ _ => funext fun _ => show (0 : K) + 0 + 0 + 0 + 0 = (0 + 0 + (0 + 0 + 0 + 0)) + 0 by simp)
  left := twist_ext
    (fun x => Twist.ext (one_mul x.label) (by funext; exact zero_add _))
    (fun _ => by funext; exact zero_add _)
    (fun _ => funext fun _ => zero_add _)
    (fun _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)
    (fun _ _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)
  right := twist_ext
    (fun x => Twist.ext (mul_one x.label) (by funext; exact add_zero _))
    (fun _ => by funext; exact add_zero _)
    (fun _ => funext fun _ => add_zero _)
    (fun _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)
    (fun _ _ => funext fun _ => show (0 : K) + 0 + 0 = 0 by simp)

end CatLib.TwoCategory.HigherCenter
