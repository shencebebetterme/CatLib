/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:46:18 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.DeligneGL
public import CatLib.CategoryTheory.Linear.BraidedFunctorClasses

/-! # The universal property of the general linear interpolation category -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Idempotents Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe v
variable {k : Type v} [CommRing k] (t : k) (D : Type (v+1)) [Category.{v} D]
    [MonoidalCategory D] [SymmetricCategory D] [Preadditive D] [Linear k D]

/-- Isomorphism of objects of categorical dimension t. -/
def objectIso : Setoid {X : D // HasDimension t X} where
  r X Y := Nonempty (X.val ≅ Y.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- Isomorphism classes of objects of dimension t. -/
abbrev ObjectClasses := Quotient (objectIso t D)

/-- The map on classes sends a tensor functor to its value on [1,0]. -/
def atGenerator : LinearBraidedFunctor.Classes k (DeligneGL t) D → ObjectClasses t D :=
  Quotient.map
    (fun F => ⟨F.toFunctor.obj (generator t), (dimension_generator t).map F.toFunctor⟩)
    (by
      rintro F G ⟨e,_⟩
      exact ⟨e.app (generator t)⟩)

variable [MonoidalPreadditive D] [MonoidalLinear k D]
    [HasFiniteBiproducts D] [IsIdempotentComplete D]

/-- EGNO 9.12.10(ii). The target only needs finite biproducts and
split idempotents in addition to its linear symmetric tensor structure.
The objects on the right carry the required dualizability condition. -/
def universalProperty : LinearBraidedFunctor.Classes k (DeligneGL t) D ≃ ObjectClasses t D :=
  Equiv.ofBijective (atGenerator t D) (by
    constructor
    · rintro ⟨F⟩ ⟨G⟩ e
      obtain ⟨i⟩ := Quotient.exact e
      obtain ⟨u,hu,_⟩ := iso_of_generator (F := F.toFunctor) (G := G.toFunctor) i
      exact Quotient.sound ⟨u,hu⟩
    · rintro ⟨⟨X,Y,p,h⟩⟩
      let F : LinearBraidedFunctor k (DeligneGL t) D := { toFunctor := realize X Y h }
      exact ⟨Quotient.mk _ F,Quotient.sound ⟨realizeGenerator X Y h⟩⟩)

theorem universalProperty_apply (F : LinearBraidedFunctor k (DeligneGL t) D) :
    universalProperty t D (Quotient.mk _ F) =
      Quotient.mk (objectIso t D)
        ⟨F.toFunctor.obj (generator t), (dimension_generator t).map F.toFunctor⟩ := rfl

end CatLib.OrientedBrauer
