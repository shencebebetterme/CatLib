/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:03:36 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Hyperbolic
public import CatLib.RepresentationTheory.OrientedBrauer.SignedDeligne

/-! # Restriction between Deligne categories

EGNO 9.12.10(iv) and 9.12.13(iv). Adjoin one trivial line in
the general linear and orthogonal cases, or a symplectic plane
in the symplectic case. These constructions work over a commutative
ring, without assuming that the parameters are nonintegral.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe v
variable {k : Type v} [CommRing k] (t : k)

/-- The sum of [1,0] with the tensor unit in rank t - 1. -/
abbrev restrictedGenerator : DeligneGL (t - 1) :=
  ⨁ fun j : Bool => if j then generator (t - 1) else 𝟙_ _

theorem dimension_restrictedGenerator : HasDimension t (restrictedGenerator t) := by
  let P := SignedForm.unit k (DeligneGL (t - 1))
  have h : HasDimension (1 : k) (𝟙_ (DeligneGL (t - 1))) := ⟨P.Y,P.pair,P.dimension⟩
  simpa only [sub_add_cancel] using (dimension_generator (t - 1)).add h

/-- EGNO 9.12.10(iv). Restriction in the general linear tower. -/
abbrev restrictGL : DeligneGL t ⥤ DeligneGL (t - 1) :=
  realize _ (restrictedGenerator t)ᘁ ((dimension_iff _ _).mp (dimension_restrictedGenerator t))

/-- The restriction of [1,0] is [1,0] plus the tensor unit. -/
def restrictGLGenerator : (restrictGL t).obj (generator t) ≅ restrictedGenerator t :=
  realizeGenerator _ _ _

/-- The generating form on the completed signed category. -/
def standardForm (s : k) : SignedForm t s (SignedDeligne t s) :=
  (universalForm t s).map (inclusion _)

/-- The orthogonal sum of the standard form and a unit line. -/
def restrictedOrthogonalForm : SignedForm t 1 (DeligneO (t - 1)) :=
  ((standardForm (t - 1) 1).sum (SignedForm.unit k _)).reparam (sub_add_cancel _ _)

/-- EGNO 9.12.13(iv). Orthogonal restriction. -/
abbrev restrictO : DeligneO t ⥤ DeligneO (t - 1) :=
  (restrictedOrthogonalForm t).realize

/-- The orthogonal sum of the standard alternating form and
the alternating plane on two copies of the unit. -/
def restrictedSymplecticForm :
    SignedForm (2 * t) (-1) (DeligneSp (2 * t - 2)) :=
  ((standardForm (2 * t - 2) (-1)).sum (SignedForm.unit k _).double).reparam
    (by rw [one_add_one_eq_two, sub_add_cancel])

/-- EGNO 9.12.13(iv). Symplectic restriction. -/
abbrev restrictSp : DeligneSp (2 * t) ⥤ DeligneSp (2 * t - 2) :=
  (restrictedSymplecticForm t).realize

end CatLib.OrientedBrauer
