/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:02:28 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-! # A four-object monoidal category

The two scalar objects, ordered by reverse Boolean order, act on the
two other objects on the right by meet and on the left by the identity.
The non-scalar part is the category of pointed sets with at most one
non-basepoint. A map's bit records whether it carries a non-basepoint to
a non-basepoint. On the scalar part the bit is fixed by the target.
This gives a small test category for one-sided unit axioms.
-/

@[expose] public section
namespace CatLib.OneSidedTensor
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- The scalar flag chooses a component. The second bit specifies the
scalar, or records the presence of a non-basepoint. -/
structure Obj where
  scalar : Bool
  live : Bool

/-- On the scalar component there is at most one map. On the other
component the only choice is the image of a non-basepoint. -/
structure Arrow (X Y : Obj) where
  same : X.scalar = Y.scalar
  bit : Bool
  src : bit = true → X.live = true
  tgt : bit = true → Y.live = true
  fixed : Y.scalar = true → bit = Y.live

variable {X Y Z W : Obj}

@[ext] theorem Arrow.ext {f g : Arrow X Y} (h : f.bit = g.bit) : f = g := by
  cases f
  cases g
  congr

theorem Arrow.src_bit (f : Arrow X Y) : (X.live && f.bit) = f.bit := by
  cases h : f.bit
  · exact Bool.and_false _
  · rw [f.src h]; rfl

theorem Arrow.tgt_bit (f : Arrow X Y) : (f.bit && Y.live) = f.bit := by
  cases h : f.bit
  · rfl
  · rw [f.tgt h]; rfl

def Arrow.id (X : Obj) : Arrow X X := ⟨rfl, X.live, fun h => h, fun h => h, fun _ => rfl⟩

def Arrow.comp (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z where
  same := f.same.trans g.same
  bit := f.bit && g.bit
  src h := f.src (Bool.and_eq_true _ _ |>.mp h).1
  tgt h := g.tgt (Bool.and_eq_true _ _ |>.mp h).2
  fixed h := by rw [f.fixed (g.same.trans h), g.src_bit, g.fixed h]

instance : Category Obj where
  Hom := Arrow
  id := Arrow.id
  comp := Arrow.comp
  id_comp f := Arrow.ext f.src_bit
  comp_id f := Arrow.ext f.tgt_bit
  assoc _ _ _ := Arrow.ext (Bool.and_assoc _ _ _)

@[simp] theorem comp_bit (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).bit = (f.bit && g.bit) := rfl
@[simp] theorem id_bit (X : Obj) : (𝟙 X : X ⟶ X).bit = X.live := rfl
@[simp] theorem cast_bit (h : X = Y) : (eqToHom h).bit = X.live := by cases h; rfl

/-- A scalar on the right acts by meet, a non-scalar forgets the left factor. -/
def act (s x y : Bool) : Bool := if s then x && y else y

theorem act_assoc (s t x y z : Bool) :
    act t (act s x y) z = act (s && t) x (act t y z) := by
  cases s <;> cases t <;> simp [act, Bool.and_assoc]

theorem act_comp (s x y u v : Bool) :
    (act s x y && act s u v) = act s (x && u) (y && v) := by
  cases s <;> simp [act, Bool.and_left_comm, Bool.and_comm]

def tensor (X Y : Obj) : Obj := ⟨X.scalar && Y.scalar, act Y.scalar X.live Y.live⟩

def map (f : X ⟶ Y) (g : Z ⟶ W) : tensor X Z ⟶ tensor Y W where
  same := by simp only [tensor, f.same, g.same]
  bit := act Z.scalar f.bit g.bit
  src := by
    simp only [tensor, act]
    split
    · simp only [Bool.and_eq_true]
      exact fun h => ⟨f.src h.1, g.src h.2⟩
    · exact g.src
  tgt := by
    simp only [tensor, act, g.same]
    split
    · simp only [Bool.and_eq_true]
      exact fun h => ⟨f.tgt h.1, g.tgt h.2⟩
    · exact g.tgt
  fixed := by
    simp only [tensor, Bool.and_eq_true]
    rintro ⟨h, k⟩
    rw [f.fixed h, g.fixed k, g.same]

@[simp] theorem map_bit (f : X ⟶ Y) (g : Z ⟶ W) :
    (map f g).bit = act Z.scalar f.bit g.bit := rfl

theorem map_comp {P Q : Obj} (f : X ⟶ Y) (g : Z ⟶ W) (p : Y ⟶ P) (q : W ⟶ Q) :
    map f g ≫ map p q = map (f ≫ p) (g ≫ q) := by
  apply Arrow.ext
  simp only [comp_bit, map_bit, g.same, act_comp]

def unit : Obj := ⟨true, true⟩

theorem assoc (X Y Z : Obj) : tensor (tensor X Y) Z = tensor X (tensor Y Z) := by
  simp only [tensor, Bool.and_assoc, act_assoc]

theorem left (X : Obj) : tensor unit X = X := by
  cases X with | mk s b => cases s <;> simp [tensor, act, unit]

theorem right (X : Obj) : tensor X unit = X := by
  simp [tensor, act, unit]

theorem cast_naturality {P Q : Obj} (f : X ⟶ Y) (g : P ⟶ Q) (a : X = P) (b : Y = Q)
    (h : f.bit = g.bit) : f ≫ eqToHom b = eqToHom a ≫ g := by
  subst P Q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Arrow.ext h

instance : MonoidalCategory Obj where
  tensorObj := tensor
  tensorHom := map
  whiskerLeft X _ _ f := map (𝟙 X) f
  whiskerRight f Y := map f (𝟙 Y)
  tensorUnit := unit
  associator X Y Z := eqToIso (assoc X Y Z)
  leftUnitor X := eqToIso (left X)
  rightUnitor X := eqToIso (right X)
  tensorHom_def f g := by rw [map_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom := map_comp
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h :=
    cast_naturality _ _ (assoc _ _ _) (assoc _ _ _) (act_assoc _ _ _ _ _)
  leftUnitor_naturality f := by
    refine cast_naturality _ _ (left _) (left _) ?_
    simp [act, unit]
  rightUnitor_naturality f := by
    refine cast_naturality _ _ (right _) (right _) ?_
    simp [act, unit]
  pentagon A B C D := by
    apply Arrow.ext
    simp only [comp_bit, eqToIso.hom, cast_bit, map_bit, id_bit, tensor, act_assoc, Bool.and_assoc,
      Bool.and_self]
  triangle A B := by
    apply Arrow.ext
    simp only [comp_bit, eqToIso.hom, cast_bit, map_bit, id_bit, tensor, act_assoc, Bool.and_self]

end CatLib.OneSidedTensor
