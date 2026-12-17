/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:53:00 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.SignedDeligne

/-! # The universal properties of orthogonal and symplectic interpolation -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory Idempotents Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe v
variable {k : Type v} [CommRing k] (t s : k) (D : Type (v+1)) [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [SymmetricCategory D]

/-- The form carried by the image of the generator. -/
def imageForm (F : LinearBraidedFunctor k (SignedDeligne t s) D) : SignedForm t s D :=
  (universalForm t s).map (inclusion _ ⋙ F.toFunctor)

theorem imageForm_X (F : LinearBraidedFunctor k (SignedDeligne t s) D) :
    (imageForm t s D F).X = F.toFunctor.obj (standard t s) := rfl

/-- Evaluation of a functor class at [1], retaining its pairing. -/
def atStandard : LinearBraidedFunctor.Classes k (SignedDeligne t s) D →
    Quotient (SignedForm.isometry t s D) :=
  Quotient.map (imageForm t s D) (by
    rintro F G ⟨e,h⟩
    let a := Functor.isoWhiskerLeft (inclusion (Word t (some s))) e
    let : a.hom.IsMonoidal :=
      inferInstanceAs (Functor.whiskerLeft (inclusion (Word t (some s))) e.hom).IsMonoidal
    exact ⟨a.app _, (universalForm t s).map_isometry a⟩)

variable [MonoidalPreadditive D] [MonoidalLinear k D] [HasFiniteBiproducts D]
    [IsIdempotentComplete D]

/-- EGNO 9.12.13(ii), uniformly for symmetric and skew-symmetric forms.
The quotient on the right uses ordinary isometry of the bilinear forms. -/
def signedUniversal : LinearBraidedFunctor.Classes k (SignedDeligne t s) D ≃
    Quotient (SignedForm.isometry t s D) :=
  Equiv.ofBijective (atStandard t s D) (by
    constructor
    · rintro ⟨F⟩ ⟨G⟩ e
      obtain ⟨i,hi⟩ := Quotient.exact e
      obtain ⟨a,ha,_⟩ := iso_of_isometry
        (F := inclusion (Word t (some s)) ⋙ F.toFunctor)
        (G := inclusion (Word t (some s)) ⋙ G.toFunctor) i hi
      obtain ⟨b,hb,_⟩ := extend_monoidal_iso (F := F.toFunctor) (G := G.toFunctor) a
      exact Quotient.sound ⟨b,hb⟩
    · rintro ⟨P⟩
      let F : LinearBraidedFunctor k (SignedDeligne t s) D := { toFunctor := P.realize }
      exact ⟨Quotient.mk _ F,Quotient.sound P.realize_isometry⟩)

theorem signedUniversal_apply (F : LinearBraidedFunctor k (SignedDeligne t s) D) :
    signedUniversal t s D (Quotient.mk _ F) =
      Quotient.mk (SignedForm.isometry t s D) (imageForm t s D F) := rfl

/-- The orthogonal category represents objects with a symmetric form. -/
def orthogonalUniversal : LinearBraidedFunctor.Classes k (DeligneO t) D ≃
    Quotient (SignedForm.isometry t 1 D) :=
  signedUniversal t 1 D

/-- The symplectic category represents objects with a skew-symmetric form. -/
def symplecticUniversal : LinearBraidedFunctor.Classes k (DeligneSp t) D ≃
    Quotient (SignedForm.isometry t (-1) D) :=
  signedUniversal t (-1) D

end CatLib.OrientedBrauer
