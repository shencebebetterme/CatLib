/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:06:52 +08:00
-/
module

public import CatLib.TwoCategory.Center.Composition

/-! # The monoidal direction of the center comparison

The extension functor is a biequivalence in its own right. In this
direction the tensor and unit comparisons are strict, even though
evaluation at the unit need not preserve composition on the nose.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {G H J K : Type*} [Group G] [Group H] [Group J] [AddCommGroup K]
  (r : H →* G)

variable {X Y : Relative r K}

/-- Evaluate the comparison cochain on stabilizer loops. -/
def fromEndMap (t : (toEnd r).obj X ⟶ (toEnd r).obj Y) : X ⟶ Y where
  point := (atUnit r).symm.injective t.point
  cmp _ _ a := t.cmp 1 1 a
  unit _ := t.unit 1
  square _ _ _ a b := t.square 1 1 1 a b

/-- The component at the arrow from 1 to i is the required change of gauges. -/
def fromEndMapIso (t : (toEnd r).obj X ⟶ (toEnd r).obj Y) :
    (toEnd r).map (fromEndMap r t) ≅ t :=
  Change.iso {
    app := fun i => t.cmp 1 i 1
    natural := fun i j a => by
      have p := t.square 1 i j 1 a
      have q := t.square 1 1 j a 1
      change X.cell () () () 1 a + _ = _ + Y.cell () () () 1 a at p
      change X.cell () () () a 1 + _ = _ + Y.cell () () () a 1 at q
      rw [X.left, Y.left, one_mul] at p
      rw [X.right, Y.right, mul_one] at q
      change t.cmp 1 1 a + t.cmp 1 j 1 = _
      linear_combination (norm := abel) p - q }

/-- A modification between two extended transformations is constant. -/
def fromEndChange {f g : X ⟶ Y} (s : (toEnd r).map f ⟶ (toEnd r).map g) : f ⟶ g :=
  ⟨fun _ => s.app 1, fun _ _ a => s.natural 1 1 a⟩

theorem toEndChange_apply {f g : X ⟶ Y} (s : (toEnd r).map f ⟶ (toEnd r).map g) :
    (toEnd r).map₂ (fromEndChange r s) = s := by
  apply Change.ext
  funext i
  have h := s.natural 1 i 1
  change f.cmp () () 1 + s.app i = s.app 1 + g.cmp () () 1 at h
  rw [f.unit, g.unit, zero_add, add_zero] at h
  exact h.symm

instance toEnd_isBiequivalence : IsBiequivalence (toEnd (K := K) r) where
  onHom X Y := {
    full := ⟨fun {f g} s => ⟨fromEndChange r s, toEndChange_apply r s⟩⟩
    faithful := ⟨fun {f g s t} h => by
      apply Change.ext
      funext i
      cases i
      exact congrArg (fun m : (toEnd r).map f ⟶ (toEnd r).map g => m.app 1) h⟩
    essSurj := ⟨fun t => ⟨fromEndMap r t, ⟨fromEndMapIso r t⟩⟩⟩ }
  onObjects F := ⟨(relativeComparison r K).functor.obj F, ⟨reverse (endRoundTrip r F)⟩⟩

/-- The direction sending a central object to a bimodule endofunctor. -/
def centerToEnd (G K : Type*) [Group G] [AddCommGroup K] :
    Biequivalence (Z₁ G K) (BimoduleEnd (MonoidHom.id G) K) :=
  ⟨toEnd _, toEnd_isBiequivalence _⟩

end CatLib.TwoCategory.HigherCenter
