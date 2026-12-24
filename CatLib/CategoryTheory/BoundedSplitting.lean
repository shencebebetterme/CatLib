/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:31:07 +08:00
-/
module

public import CatLib.CategoryTheory.TriangleIdempotent
public import CatLib.CategoryTheory.HeartSplitting
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-! # Idempotent completeness for bounded objects

For Chen, Proposition 4.1, it is essential to obtain idempotent completeness
of the bounded derived category without assuming any infinite sums. We prove
the more general statement for a t-structure on a pretriangulated category,
by induction on the width of an interval supporting an object.
-/

@[expose] public section
namespace CatLib.TStructure

open CategoryTheory Category Limits Pretriangulated Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- Both bounds on the t-amplitude descend along a retract `X ↪ Y`. -/
theorem retract_bounds {X Y : C} (r : Retract X Y) (a b : ℤ)
    [t.IsGE Y a] [t.IsLE Y b] : t.IsGE X a ∧ t.IsLE X b := by
  constructor
  · rw [t.isGE_iff_orthogonal (a - 1) a (by lia)]
    intro Z f hZ
    have h := t.zero (f ≫ r.i) (a - 1) a
    simpa using congrArg (· ≫ r.r) h
  · rw [t.isLE_iff_orthogonal b (b + 1) rfl]
    intro Z f hZ
    have h := t.zero (r.r ≫ f) b (b + 1)
    simpa using congrArg (r.i ≫ ·) h

instance bounded_stableUnderRetracts : t.bounded.IsStableUnderRetracts where
  of_retract r h := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
    obtain ⟨h₁, h₂⟩ := retract_bounds t r a b
    exact ⟨⟨a, h₁⟩, ⟨b, h₂⟩⟩

/-- A single degree is a translate of the heart. In particular every
projector on an object concentrated in degree `a` splits. -/
theorem splits_pure (X : C) (a : ℤ) [t.IsGE X a] [t.IsLE X a] :
    SplitsIdempotentsAt X := by
  let := t.hasHeartFullSubcategory
  let := heart_idempotentComplete t t.heart.FullSubcategory
  let Y : t.heart.FullSubcategory :=
    ⟨X⟦a⟧, (t.mem_heart_iff _).mpr ⟨t.isLE_shift _ a a 0, t.isGE_shift _ a a 0⟩⟩
  exact SplitsIdempotentsAt.of_fullyFaithful (t.heart.ι ⋙ shiftFunctor C (-a)) (X := Y)
    ((shiftEquiv C a).unitIso.symm.app X) (IsIdempotentComplete.idempotents_split Y)

set_option backward.defeqAttrib.useBackward true in
/-- Truncate below the last degree and glue the two image projectors.
The induction uses the interval `[a, a + n]` and allows zero objects. -/
theorem splits_interval (a : ℤ) (n : ℕ) (X : C)
    [t.IsGE X a] [t.IsLE X (a + n)] : SplitsIdempotentsAt X := by
  induction n generalizing X with
  | zero =>
    have : t.IsLE X a := t.isLE_of_le X (a + (0 : ℕ)) a
    exact splits_pure t X a
  | succ n ih =>
    let b := a + (n : ℤ)
    let L := t.truncLE b
    let R := t.truncGT b
    have hT := t.triangleLEGT_distinguished b X
    have hL : t.IsGE (L.obj X) a := by
      have := t.isGE_shift (R.obj X) (b + 1) (-1) (b + 2)
      exact t.isGE₂ _ (inv_rot_of_distTriang _ hT) a
        (t.isGE_of_ge ((R.obj X)⟦(-1 : ℤ)⟧) a (b + 2) (by unfold b; lia)) (inferInstanceAs (t.IsGE X a))
    have hR : t.IsLE (R.obj X) (b + 1) := by
      have := t.isLE_shift (L.obj X) b 1 (b - 1)
      exact t.isLE₂ _ (rot_of_distTriang _ hT) (b + 1)
        (t.isLE_of_le X (a + (n.succ : ℕ)) _ (by unfold b; lia))
        (t.isLE_of_le ((L.obj X)⟦(1 : ℤ)⟧) (b - 1) (b + 1))
    intro p hp
    obtain ⟨U, i, r, hi, hr⟩ := ih (L.obj X) (L.map p) (by rw [← L.map_comp, hp])
    obtain ⟨V, j, s, hj, hs⟩ := splits_pure t (R.obj X) (b + 1) (R.map p)
      (by rw [← R.map_comp, hp])
    obtain ⟨Y, k, q, hk, hq, _⟩ := SplitsIdempotentsAt.split_middle hT
      ((t.triangleLEGT b).map p) hp i r j s hi hr hj hs
    exact ⟨Y, k, q, hk, hq⟩

/-- Every idempotent on a bounded object has an image, even if the ambient
category admits unsplit projectors. -/
theorem splits_bounded (X : C) (hX : t.bounded X) : SplitsIdempotentsAt X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hX
  have := t.isLE_of_le X b (a + (b - a).toNat)
  exact splits_interval t a (b - a).toNat X

/-- The full subcategory of bounded objects in any t-structure is
idempotent complete. The splitting inherits the original bounds. -/
instance bounded_idempotentComplete : IsIdempotentComplete t.bounded.FullSubcategory where
  idempotents_split X p hp := by
    obtain ⟨Y, i, r, hi, hr⟩ := splits_bounded t X.obj X.property p.hom
      (congrArg InducedCategory.Hom.hom hp)
    have hY := t.bounded.prop_of_retract (show Retract Y X.obj from ⟨i, r, hi⟩) X.property
    exact ⟨⟨Y, hY⟩, ObjectProperty.homMk i, ObjectProperty.homMk r,
      ObjectProperty.hom_ext _ hi, ObjectProperty.hom_ext _ hr⟩

end CatLib.TStructure
