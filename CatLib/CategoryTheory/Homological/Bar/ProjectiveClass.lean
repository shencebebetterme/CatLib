/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:44:03 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Resolution
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Retract

/-! # Projective objects and exactness for an arbitrary comonad

GHS Definition 2.4 through Definition 2.8. Projectivity alone does
not require any additive structure.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] (T : Comonad C) {X Y : C}

namespace Bar

/-- The comultiplication is a section of the counit at any free object. -/
theorem split_free (X : C) : IsSplitEpi (T.ε.app (T.obj X)) :=
  IsSplitEpi.mk' ⟨T.δ.app X, T.left_counit X⟩

theorem split_retract (r : Retract X Y) [IsSplitEpi (T.ε.app Y)] :
    IsSplitEpi (T.ε.app X) := by
  refine IsSplitEpi.mk' ⟨r.i ≫ section_ (T.ε.app Y) ≫ T.map r.r, ?_⟩
  rw [assoc, assoc, T.ε.naturality, IsSplitEpi.id_assoc]
  exact r.retract

/-- GHS Corollary 2.6. -/
theorem split_iff_retract :
    IsSplitEpi (T.ε.app X) ↔ ∃ Y, Nonempty (Retract X (T.obj Y)) := by
  constructor
  · intro h
    exact ⟨X, ⟨⟨section_ (T.ε.app X), _, IsSplitEpi.id _⟩⟩⟩
  · rintro ⟨Y, ⟨r⟩⟩
    let := split_free T Y
    exact split_retract T r

/-- GHS Lemma 2.7. -/
theorem split_of_projective {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U) [U.Faithful]
    (X : C) [Projective X] : IsSplitEpi (a.toComonad.ε.app X) :=
  IsSplitEpi.mk' ⟨Projective.factorThru (P := X) (𝟙 X) (a.counit.app X), Projective.factorThru_comp (P := X) (𝟙 X) (a.counit.app X)⟩

end Bar

/-- The Hom test for `G`-exactness. -/
def ComonadExact [HasZeroMorphisms C] (T : Comonad C) (S : ShortComplex C) : Prop :=
  ∀ (V : C) (b : T.obj V ⟶ S.X₂), b ≫ S.g = 0 → ∃ x, x ≫ S.f = b

namespace Augmented
variable [Preadditive C]

/-- Exactness tested on the free objects, including at the augmentation. -/
structure ExactFor (P : Augmented C) (T : Comonad C) : Prop where
  first : ∀ (V : C) (b : T.obj V ⟶ P.obj 0), ∃ x, x ≫ P.d 0 = b
  exact : ∀ n, ComonadExact T (ShortComplex.mk _ _ (P.square n))

/-- Projectivity and exactness expressed just in terms of the comonad. -/
structure ComonadResolves (P : Augmented C) (T : Comonad C) : Prop where
  projective : ∀ n, IsSplitEpi (T.ε.app (P.obj (n+1)))
  first : ∀ (V : C) (b : T.obj V ⟶ P.obj 0), ∃ x, x ≫ P.d 0 = b
  exact : ∀ n, ComonadExact T (ShortComplex.mk _ _ (P.square n))

theorem ComonadResolves.toExactFor {P : Augmented C} {T : Comonad C}
    (r : P.ComonadResolves T) : P.ExactFor T := ⟨r.first, r.exact⟩

end Augmented

end CatLib
