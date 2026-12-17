/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:55:14 +08:00
-/
module

public import CatLib.TwoCategory.Adjoints
public import CatLib.TwoCategory.Linear
public import CatLib.CategoryTheory.Abelian.TraceRadical
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Planar traces of 2-cells

Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*,
Definitions 2.2.1–2.2.2. Each arrow has the same left and right adjoint and
the two rotations of a coupon coincide. Neither strictness nor compatibility
with horizontal composition of the choices is needed for these results.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {X Y : B} {f g h : X ⟶ Y}

/-- An ambidextrous adjunction, `f ⊣ star` and `star ⊣ f`. -/
structure Ambi (f : X ⟶ Y) where
  star : Y ⟶ X
  out : Bicategory.Adjunction f star
  back : Bicategory.Adjunction star f

namespace Ambi
variable (a : Ambi f) (b : Ambi g)

/-- Reverse a strand by exchanging its adjunctions. -/
abbrev flip : Ambi a.star := ⟨f, a.back, a.out⟩

/-- Close at the source object `X` using the cup of `f` and cap of `f*`. -/
def left (u : f ⟶ f) : 𝟙 X ⟶ 𝟙 X := a.out.unit ≫ u ▷ a.star ≫ a.back.counit

/-- Close at the target object `Y` using the cup of `f*` and cap of `f`. -/
def right (u : f ⟶ f) : 𝟙 Y ⟶ 𝟙 Y := a.back.unit ≫ a.star ◁ u ≫ a.out.counit

/-- Sliding a coupon across the cup changes it into its right mate. -/
theorem cup (u : f ⟶ g) :
    a.out.unit ≫ u ▷ a.star =
      b.out.unit ≫ g ◁ conjugateEquiv b.out a.out u := by
  apply b.out.homEquiv₁.injective
  calc
    _ = (ρ_ _).hom ≫ conjugateEquiv b.out a.out u := by
      rw [conjugateEquiv_apply', Bicategory.Adjunction.homEquiv₁_apply]
      bicategory
    _ = _ := by
      rw [← Equiv.symm_apply_eq, Bicategory.Adjunction.homEquiv₁_symm_apply]
      bicategory

/-- Sliding a coupon across the opposite cap gives the same right mate. -/
theorem cap (u : f ⟶ g) :
    b.star ◁ u ≫ b.out.counit = (conjugateEquiv b.out a.out u) ▷ f ≫ a.out.counit := by
  apply a.out.homEquiv₂.injective
  calc
    _ = conjugateEquiv b.out a.out u ≫ (λ_ _).inv := by
      rw [conjugateEquiv_apply', Bicategory.Adjunction.homEquiv₂_apply]
      bicategory
    _ = _ := by
      rw [← Equiv.symm_apply_eq, Bicategory.Adjunction.homEquiv₂_symm_apply]
      bicategory

end Ambi

/-- The trace fragment of planar pivotality. For each `u : f ⟶ g`,
the clockwise and anticlockwise mates `g* ⟶ f*` agree. -/
structure Planar (B : Type*) [Bicategory B] where
  dual : ∀ {X Y : B} (f : X ⟶ Y), Ambi f
  rotation : ∀ {X Y : B} {f g : X ⟶ Y} (u : f ⟶ g),
    conjugateEquiv (dual f).back (dual g).back
      (conjugateEquiv (dual g).out (dual f).out u) = u

namespace Planar
variable (P : Planar B)

include P in
/-- Chosen adjunctions supply the underlying adjoint-existence property. -/
theorem hasAdjoints : HasAdjoints B where
  isLeftAdjoint f := ⟨(P.dual f).star, (P.dual f).out⟩
  isRightAdjoint f := ⟨(P.dual f).star, (P.dual f).back⟩

/-- Rotating `u : f ⟶ g` gives `u* : g* ⟶ f*`. -/
def mate (u : f ⟶ g) := conjugateEquiv (P.dual g).out (P.dual f).out u

@[simp] theorem mate_id (f : X ⟶ Y) : P.mate (𝟙 f) = 𝟙 (P.dual f).star :=
  conjugateEquiv_id _

theorem mate_comp (u : f ⟶ g) (v : g ⟶ h) :
    P.mate (u ≫ v) = P.mate v ≫ P.mate u :=
  (Bicategory.conjugateEquiv_comp _ _ _ _ _).symm

/-- Rotate across the cap used by the left trace. -/
theorem reverse_cap (u : f ⟶ g) :
    f ◁ P.mate u ≫ (P.dual f).back.counit = u ▷ (P.dual g).star ≫ (P.dual g).back.counit := by
  have e := (P.dual g).flip.cap (P.dual f).flip (P.mate u)
  erw [P.rotation u] at e
  exact e

/-- Left closure is invariant under cyclic moves of coupons on parallel strands. -/
theorem cyclic_left (u : f ⟶ g) (v : g ⟶ f) :
    (P.dual f).left (u ≫ v) = (P.dual g).left (v ≫ u) := by
  simp only [Ambi.left, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% ((P.dual f).cup (P.dual g) u)]
  change (P.dual g).out.unit ≫ g ◁ P.mate u ≫ _ = _
  rw [whisker_exchange_assoc, P.reverse_cap]

/-- Rotate across the cup used by the right trace. -/
theorem reverse_cup (u : f ⟶ g) :
    (P.dual g).back.unit ≫ P.mate u ▷ g = (P.dual f).back.unit ≫ (P.dual f).star ◁ u := by
  have e := (P.dual g).flip.cup (P.dual f).flip (P.mate u)
  erw [P.rotation u] at e
  exact e

/-- Right closure is invariant under cyclic moves too. -/
theorem cyclic_right (u : f ⟶ g) (v : g ⟶ f) :
    (P.dual f).right (u ≫ v) = (P.dual g).right (v ≫ u) := by
  simp only [Ambi.right, whiskerLeft_comp, Category.assoc]
  rw [(P.dual g).cap (P.dual f) v]
  change (P.dual f).back.unit ≫ _ ≫ P.mate v ▷ _ ≫ _ = _
  rw [whisker_exchange_assoc, reassoc_of% (P.reverse_cup v)]

variable (k : Type*) [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyLinear k B]

/-- Linear left planar trace with values in endomorphisms of `𝟙 X`. -/
def leftTrace (X Y : B) : CyclicTrace k (X ⟶ Y) (𝟙 X ⟶ 𝟙 X) where
  tr f := {
    toFun := (P.dual f).left
    map_add' u v := by
      simp only [Ambi.left, LocallyAdditive.add_whiskerRight, Preadditive.add_comp,
        Preadditive.comp_add]
    map_smul' r u := by
      simp only [Ambi.left, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply] }
  cyclic := P.cyclic_left

/-- Linear right planar trace with values in endomorphisms of `𝟙 Y`. -/
def rightTrace (X Y : B) : CyclicTrace k (X ⟶ Y) (𝟙 Y ⟶ 𝟙 Y) where
  tr f := {
    toFun := (P.dual f).right
    map_add' u v := by
      simp only [Ambi.right, LocallyAdditive.whiskerLeft_add, Preadditive.add_comp,
        Preadditive.comp_add]
    map_smul' r u := by
      simp only [Ambi.right, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply] }
  cyclic := P.cyclic_right

end Planar
end CatLib.TwoCategory.StateSum
