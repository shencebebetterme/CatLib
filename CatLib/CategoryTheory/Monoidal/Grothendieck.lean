/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from the Grothendieck ring file of quantum-topology.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.RingQuot
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.RingTheory.FreeRing

/-! # The Grothendieck ring of a monoidal category with zero morphisms

The presentation by objects and short exact sequences makes sense before assuming
abelianity. It also describes the ring for functors preserving finite limits and
colimits without choosing any representatives of isomorphism classes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Relations in the object-generator presentation of the Grothendieck ring. The exact
sequence relation uses zero morphisms and the product uses the given tensor. -/
inductive GrothendieckRelation : FreeRing C → FreeRing C → Prop where
  /-- Isomorphic objects represent the same class. -/
  | iso {X Y : C} (e : X ≅ Y) : GrothendieckRelation (.of X) (.of Y)
  /-- A short exact sequence adds its outer terms. -/
  | exactSeq (S : ShortComplex C) (h : S.ShortExact) :
      GrothendieckRelation (.of S.X₂) (.of S.X₁ + .of S.X₃)
  /-- Tensor product induces multiplication. -/
  | tensor (X Y : C) : GrothendieckRelation (.of (X ⊗ Y)) (.of X * .of Y)
  /-- The tensor unit gives the ring identity. -/
  | unit : GrothendieckRelation (.of (𝟙_ C)) 1

/-- The universal ring receiving an isomorphism-invariant, exact-additive and
tensor-multiplicative class of objects. This is the presentation of §4.5 by all objects. -/
abbrev GrothendieckRing (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C] :=
  RingQuot (GrothendieckRelation (C := C))

namespace GrothendieckRing

/-- Send the object `X` to its generator in the Grothendieck ring. -/
def of (X : C) : GrothendieckRing C := RingQuot.mkRingHom _ (FreeRing.of X)

/-- Isomorphic objects have the same class. -/
theorem of_iso {X Y : C} (e : X ≅ Y) : of X = of Y :=
  RingQuot.mkRingHom_rel (.iso e)

/-- The class of the middle term of `S` is the sum of the classes of its ends. -/
theorem of_shortExact (S : ShortComplex C) (h : S.ShortExact) : of S.X₂ = of S.X₁ + of S.X₃ :=
  (RingQuot.mkRingHom_rel (.exactSeq S h)).trans (map_add _ _ _)

/-- Multiplication of classes of actual objects computes their ordered tensor product. -/
@[simp] theorem of_tensor (X Y : C) : of (X ⊗ Y) = of X * of Y :=
  (RingQuot.mkRingHom_rel (.tensor X Y)).trans (map_mul _ _ _)

/-- The class of the tensor unit is the ring identity. -/
@[simp] theorem of_unit : of (𝟙_ C) = 1 :=
  (RingQuot.mkRingHom_rel .unit).trans (map_one _)

/-- Additive-on-exact-sequences, multiplicative-on-tensors invariants `f` yield ring maps. -/
def lift {R : Type*} [Ring R] (f : C → R)
    (iso : ∀ {X Y : C}, (X ≅ Y) → f X = f Y)
    (add : ∀ (S : ShortComplex C), S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃)
    (mul : ∀ X Y, f (X ⊗ Y) = f X * f Y) (unit : f (𝟙_ C) = 1) :
    GrothendieckRing C →+* R :=
  RingQuot.lift ⟨FreeRing.lift f, by
    intro x y h
    cases h with
    | iso e => simpa using iso e
    | exactSeq S h => simpa using add S h
    | tensor X Y => simpa using mul X Y
    | unit => simpa using unit⟩

/-- The lift agrees with the original invariant on every object. -/
@[simp] theorem lift_of {R : Type*} [Ring R] (f : C → R) (hi ha hm hu) (X : C) :
    lift f hi ha hm hu (of X) = f X := by simp [lift, of]

/-- To prove a property on the Grothendieck ring, it suffices to check it on
`-1` and actual objects and to prove closure under addition and multiplication. -/
@[elab_as_elim]
theorem induction_on {motive : GrothendieckRing C → Prop}
    (x : GrothendieckRing C) (neg_one : motive (-1)) (of : ∀ X : C, motive (.of X))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective _ x
  induction z using FreeRing.induction_on with
  | neg_one => simpa using neg_one
  | of X => exact of X
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | mul _ _ hx hy => rw [map_mul]; exact mul _ _ hx hy

/-- All classes are integral combinations of object classes. In the ring
induction, right multiplication by a generator preserves the additive span by
the tensor relation. -/
@[elab_as_elim]
theorem add_induction_on {p : GrothendieckRing C → Prop} (x : GrothendieckRing C)
    (h_of : ∀ X : C, p (of X)) (h_add : ∀ x y, p x → p y → p (x + y))
    (h_neg : ∀ x, p x → p (-x)) : p x := by
  have aux : ∀ a y : GrothendieckRing C,
      (∀ X : C, p (y * of X)) → ∀ X : C, p (y * (a * of X)) := by
    intro f
    induction f using induction_on with
    | neg_one => intro y hy X; simpa using h_neg _ (hy X)
    | of Y =>
      intro y hy X
      rw [← of_tensor]
      exact hy _
    | add f g hf hg =>
      intro y hy X
      rw [add_mul, mul_add]
      exact h_add _ _ (hf y hy X) (hg y hy X)
    | mul f g hf hg =>
      intro y hy X
      rw [mul_assoc, ← mul_assoc y]
      exact hg _ (fun Z => by rw [mul_assoc]; exact hf y hy Z) X
  simpa using aux x 1 (fun X => by simpa using h_of X) (𝟙_ C)

/-- The braiding commutes two generators. Additive induction then gives
commutativity on the universal ring, without any finiteness assumptions. -/
theorem mul_comm_of_braided [BraidedCategory C] (x y : GrothendieckRing C) :
    x * y = y * x := by
  induction x using add_induction_on with
  | h_of X =>
    induction y using add_induction_on with
    | h_of Y => rw [← of_tensor, ← of_tensor, of_iso (β_ X Y)]
    | h_add _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | h_neg _ h => rw [mul_neg, neg_mul, h]
  | h_add _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | h_neg _ h => rw [neg_mul, mul_neg, h]

/-- Two additive maps out of the Grothendieck ring that agree on the classes of objects are
equal. -/
theorem addMonoidHom_ext {A : Type*} [AddGroup A] {f g : GrothendieckRing C →+ A}
    (h : ∀ X : C, f (of X) = g (of X)) : f = g := by
  ext x
  induction x using add_induction_on with
  | h_of X => exact h X
  | h_add x y hx hy => rw [map_add, map_add, hx, hy]
  | h_neg x hx => rw [map_neg, map_neg, hx]

/-- Two ring homomorphisms out of the Grothendieck ring that agree on the classes of objects
are equal. -/
theorem ringHom_ext {R : Type*} [Ring R] {f g : GrothendieckRing C →+* R}
    (h : ∀ X : C, f (of X) = g (of X)) : f = g :=
  RingHom.toAddMonoidHom_injective (addMonoidHom_ext (f := f.toAddMonoidHom)
    (g := g.toAddMonoidHom) h)

/-- Zero objects represent zero in the Grothendieck ring. -/
theorem of_isZero {X : C} (h : IsZero X) : of X = 0 := by
  have e : (ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) zero_comp).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ h) (h.mono _) (h.epi _)
  exact left_eq_add.mp (show of X = of X + of X from of_shortExact _ e)

end GrothendieckRing

end CatLib
