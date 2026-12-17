/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:23:37 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.Isometries
public import CatLib.RepresentationTheory.OrientedBrauer.SuperEvaluation

/-! # Integral rank representations of general linear and orthosymplectic supergroups

EGNO 9.12.10(iii) and 9.12.13(iii), using the functor of points
of §§9.11.11–12. The test algebras are all finite-dimensional
supercommutative algebras. A representation is a super space
with linear actions on its free modules, natural in the algebra.

Faithfulness would persist after composition with the faithful
forgetful functor. The permutation obstruction in sVec rules it out.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits Idempotents TensorPermutation
open Supergroup
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u
variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (p q : ℕ)

local instance splitSuper : IsIdempotentComplete (SVec k) := by
  rw [isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intros
  infer_instance

/-- Representations of GL(p|q). -/
abbrev GeneralLinearRep :=
  Supergroup.Rep (generalLinear (superSpace k p q))

/-- Representations of OSp(p|2q). -/
abbrev OrthosymplecticRep :=
  Supergroup.Rep (isometryGroup (superForm k p q).bilinear)

/-- The tautological representation of GL(p|q). -/
abbrev generalLinearStandard : GeneralLinearRep k p q := defining (superSpace k p q)

/-- The tautological representation has superdimension p - q. -/
theorem generalLinearDimension : HasDimension ((p:k) - q) (generalLinearStandard k p q) :=
  (generalLinearStandard k p q).hasDimension (dimension_superSpace k p q)

local instance underlyingPair :
    ExactPairing (generalLinearStandard k p q).V (superSpace k p q)ᘁ :=
  inferInstanceAs (ExactPairing (superSpace k p q) (superSpace k p q)ᘁ)

/-- The chosen dual of the tautological representation. -/
abbrev generalLinearDual : GeneralLinearRep k p q :=
  (generalLinearStandard k p q).contragredient (superSpace k p q)ᘁ

local instance generalLinearPair :
    ExactPairing (generalLinearStandard k p q) (generalLinearDual k p q) :=
  (generalLinearStandard k p q).pairing _

/-- EGNO 9.12.10(iii). Specialize to the representation category of GL(p|q). -/
abbrev specializeGL : DeligneGL ((p:k) - q) ⥤ GeneralLinearRep k p q :=
  realize _ (generalLinearDual k p q) ((dimension_iff _ _).mp (generalLinearDimension k p q))

/-- The image of [1,0] is the tautological GL(p|q)-module. -/
def specializeGLGenerator :
    (specializeGL k p q).obj (generator ((p:k) - q)) ≅ generalLinearStandard k p q :=
  realizeGenerator _ _ _

/-- The tautological representation with its invariant symmetric form. -/
abbrev orthosymplecticStandard : SignedForm ((p:k) - 2 * q) 1 (OrthosymplecticRep k p q) :=
  invariantForm (superForm k p q)

/-- EGNO 9.12.13(iii). Specialize to representations of OSp(p|2q). -/
abbrev specializeO : DeligneO ((p:k) - 2 * q) ⥤ OrthosymplecticRep k p q :=
  (orthosymplecticStandard k p q).realize

/-- The image of [1] is the tautological OSp(p|2q)-module. -/
def specializeOGenerator :
    (specializeO k p q).obj (standard ((p:k) - 2 * q) 1) ≅ (orthosymplecticStandard k p q).X :=
  (orthosymplecticStandard k p q).restriction.app (positive _ _)

/-- The specialization to GL(p|q) is never faithful. -/
theorem specializeGL_not_faithful : ¬ (specializeGL k p q).Faithful := by
  intro faithful
  exact not_faithful_of_no_relation (generator_no_relation k p q)
    (specializeGL k p q ⋙ Supergroup.Rep.forget _)
    (FiniteTensorCategory.growth k (SVec k)) inferInstance

/-- The specialization to OSp(p|2q) is never faithful. -/
theorem specializeO_not_faithful : ¬ (specializeO k p q).Faithful := by
  intro faithful
  exact not_faithful_of_no_relation (standard_no_relation k p q)
    (specializeO k p q ⋙ Supergroup.Rep.forget _)
    (FiniteTensorCategory.growth k (SVec k)) inferInstance

end CatLib.OrientedBrauer
