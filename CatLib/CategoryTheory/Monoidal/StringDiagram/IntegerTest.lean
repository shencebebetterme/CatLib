/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:02:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Connected
public import Mathlib.Algebra.Group.Int.Defs

/-! # A Frobenius functor detecting cycles

The one-object strict tensor category with integer endomorphisms has
addition for both composition and tensor product. The constant functor
has zero product, coproduct 1 and counit −1.
-/

@[expose] public section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
open Boundary

structure Counter : Type 1 where

namespace Counter
instance : Category.{0} Counter where
  Hom _ _ := ℤ
  id _ := 0
  comp f g := f + g
  id_comp _ := zero_add _
  comp_id _ := add_zero _
  assoc _ _ _ := add_assoc _ _ _

abbrev num {X Y : Counter} (f : X ⟶ Y) : ℤ := f
abbrev arrow {X Y : Counter} (n : ℤ) : X ⟶ Y := n

instance : MonoidalCategoryStruct Counter where
  tensorObj _ _ := ⟨⟩
  tensorHom f g := arrow (num f + num g)
  whiskerLeft _ _ _ g := g
  whiskerRight f _ := f
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

instance : MonoidalCategory Counter := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun _ _ => rfl)
  (id_tensorHom := fun _ _ _ f => zero_add (num f))
  (tensorHom_id := fun f _ => add_zero (num f))
  (tensorHom_comp_tensorHom := fun a b c d =>
    show num a + num b + (num c + num d) = num a + num c + (num b + num d) by omega)
  (associator_naturality := fun f g h => show
    num f + num g + num h + 0 = 0 + (num f + (num g + num h)) by omega)
  (leftUnitor_naturality := fun f => show 0 + num f + 0 = 0 + num f by omega)
  (rightUnitor_naturality := fun f => show num f + 0 + 0 = 0 + num f by omega)
  (pentagon := by intros; rfl)
  (triangle := by intros; rfl)

def test : Counter ⥤ Counter where
  obj _ := ⟨⟩
  map _ := arrow 0
  map_id _ := rfl
  map_comp _ _ := rfl

instance : test.LaxMonoidal where
  ε := arrow 0
  μ _ _ := arrow 0
  μ_natural_left := by intros; rfl
  μ_natural_right := by intros; rfl
  associativity := by intros; rfl
  left_unitality := by intros; rfl
  right_unitality := by intros; rfl

instance : test.OplaxMonoidal where
  η := arrow (-1)
  δ _ _ := arrow 1
  δ_natural_left := by intros; rfl
  δ_natural_right := by intros; rfl
  oplax_associativity := by intros; rfl
  oplax_left_unitality := by intros; rfl
  oplax_right_unitality := by intros; rfl

instance : IsFrobeniusMonoidal test where
  frobenius := by intros; rfl
  frobenius_inv := by intros; rfl

variable (c : I → Counter)

theorem join_zero (x : Boundary I) : num (x.join c test) = 0 := by
  induction x with
  | empty | wire => rfl
  | pair x y a b =>
    change num (x.join c test) + num (y.join c test) + 0 = 0
    rw [a,b]; rfl

theorem split_count (x : Boundary I) :
    num (x.split c test) = (x.width : ℤ) - 1 := by
  induction x with
  | empty | wire => rfl
  | pair x y a b =>
    change 1 + (num (x.split c test) + num (y.split c test)) = ((x.width + y.width : ℕ) : ℤ) - 1
    omega

theorem conjugate_count {x y : Boundary I} (f : x.obj c ⟶ y.obj c) :
    num (conjugate c test f) = (y.width : ℤ) - 1 := by
  change num (x.join c test) + (0 + num (y.split c test)) = _
  rw [join_zero,split_count,zero_add,zero_add]

theorem move_zero {a b : Boundary I} (e : Move I a b) : num (e.iso c).hom = 0 := by
  induction e with
  | refl | assoc | left | right => rfl
  | symm e h =>
    have t : num (e.iso c).hom + num (e.iso c).inv = 0 := (e.iso c).hom_inv_id
    change num (e.iso c).inv = 0
    omega
  | trans e f h l | pair e f h l =>
    change num (e.iso c).hom + num (f.iso c).hom = 0
    rw [h,l]; rfl

theorem place_num {a b : Boundary I} (k : Frame I) (f : a.obj c ⟶ b.obj c) :
    num (k.place c f) = num f := by
  induction k with
  | hole => rfl
  | left _ _ h | right _ _ h => exact h

end Counter

namespace Diagram
open Counter
variable {a b : Boundary I}

/-- Sum over all vertices of (outdegree − 1). -/
def weight : {a b : Boundary I} → Diagram I a b → ℤ
  | _, _, box _ b => (b.width : ℤ) - 1
  | _, _, identity _ => 0
  | _, _, reframe _ _ f => weight f
  | _, _, parallel f g => weight f + weight g
  | _, _, after _ f g => weight f + weight g
  | _, _, before _ f g => weight f + weight g
  | _, _, forward f g => weight f + weight g
  | _, _, backward f g => weight f + weight g

/-- Edges minus vertices plus one, with a boundary-to-boundary wire
counted as a bivalent vertex. On connected diagrams this counts cycles. -/
def excess (s : Diagram I a b) : ℤ := s.weight - ((b.width : ℤ) - 1)

def trivial (c : I → Counter) : {a b : Boundary I} → (s : Diagram I a b) → s.Label c
  | _, _, box _ _ => arrow 0
  | _, _, identity _ => PUnit.unit
  | _, _, reframe _ _ f => trivial c f
  | _, _, parallel f g => (trivial c f,trivial c g)
  | _, _, after _ f g => (trivial c f,trivial c g)
  | _, _, before _ f g => (trivial c f,trivial c g)
  | _, _, forward f g => (trivial c f,trivial c g)
  | _, _, backward f g => (trivial c f,trivial c g)

theorem test_weight (c : I → Counter) (s : Diagram I a b) (u : s.Label c) :
    num (s.value (test.obj ∘ c) (s.transport c test u)) = s.weight := by
  induction s with
  | box => exact conjugate_count _ _
  | identity => rfl
  | reframe e t s h =>
    change num (e.iso (test.obj ∘ c)).hom +
      (num (s.value (test.obj ∘ c) (s.transport c test u)) + num (t.iso (test.obj ∘ c)).hom) = s.weight
    rw [move_zero,move_zero,h,add_zero,zero_add]
  | parallel f g h k => exact congrArg₂ (· + ·) (h u.1) (k u.2)
  | after r f g h k =>
    exact congrArg₂ (· + ·) (h u.1) ((place_num _ r _).trans (k u.2))
  | before r f g h k =>
    exact congrArg₂ (· + ·) ((place_num _ r _).trans (h u.1)) (k u.2)
  | forward f g h k | backward f g h k =>
    exact congrArg₂ (· + ·) (h u.1) ((zero_add _).trans (k u.2))

theorem zero_excess_of_preserved (c : I → Counter) (s : Diagram I a b)
    (h : s.Preserved c test) : s.excess = 0 := by
  unfold excess
  rw [← test_weight c s (s.trivial c),h,conjugate_count,sub_self]

end Diagram
end CatLib.StringDiagram
