/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:01:14 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.NerveUnit
public import CatLib.FusionCategory.Grading.PicardNerveSection
public import CatLib.FusionCategory.Grading.PicardNerveTransport
public import CatLib.FusionCategory.Grading.PicardSectorNerve

/-! # The universal fourth invariant of a nondegenerate braided fusion category

Apply the monoidal inverse of the Picard boundary equivalence to the
entire nerve of braided autoequivalences. The equations at repeated vertices are forced by
`MonoidalSimplex.exists_unit`. The resulting class is
defined before a symmetry group, an action or a lift is supplied.

We use the scalar multiplying the short pentagon path to give the long
path, consistently with the native fourth obstruction. In the
transgression convention of quantum-topology R1133 the ratio is
inverted. Both signs are related by explicit formulas below.

Based on the fourth invariant of the Picard projection in
quantum-topology 4934c65, copyright 2026 Anthropic PBC, Apache-2.0.
See Davis and Kirk, *Lecture Notes in Algebraic Topology*, p. 206,
and Barkeshli, Bonderson, Cheng and Wang, *Symmetry Fractionalization,
Defects, and Gauging of Topological Phases*, p. 164.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAut

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

open PicardModule MonoidalSimplex

variable (k C) (nd : IsMugerNondegenerate C)
local notation "E" => boundaryEquivalence k C nd

/-- The Picard projection over the braided automorphism groupoid, with
one simultaneous choice of representatives and products. -/
def normalizedFrame : BrauerPicardFrame k C (BraidedAut k C) :=
  letI := monoidal k C nd
  letI := boundaryMonoidal k C nd
  letI := (E).inverseMonoidal
  nerveProducts nd (E).inverse

/-- A section on the three-skeleton of the automorphism nerve. -/
def picardSection : (normalizedFrame k C nd).Section :=
  letI := monoidal k C nd
  letI := boundaryMonoidal k C nd
  letI := (E).inverseMonoidal
  nerveSection nd (E).inverse

/-- The universal invariant in the transgression convention. On every
coherent lift the coboundary of the lifted coordinate is the base cocycle. -/
def fourthKInvariant : FourthCohomology (BraidedAut k C) kˣ :=
  (picardSection k C nd).κ₄ (BrauerPicard.pentagon k C)

/-- The same class in the orientation of CatLib's sector obstruction. -/
def fourthInvariant : FourthCohomology (BraidedAut k C) kˣ :=
  (fourthKInvariant k C nd)⁻¹

/-- Over the chosen frame all coherent lifts determine a single
transgression class. -/
theorem normalized_isFourthKInvariant_iff (κ : FourthCohomology (BraidedAut k C) kˣ) :
    (normalizedFrame k C nd).IsFourthKInvariant (BrauerPicard.pentagon k C) κ ↔
      κ = fourthKInvariant k C nd :=
  (picardSection k C nd).isFourthKInvariant_iff _ κ

theorem normalized_isFourthKInvariant :
    (normalizedFrame k C nd).IsFourthKInvariant (BrauerPicard.pentagon k C) (fourthKInvariant k C nd) :=
  (normalized_isFourthKInvariant_iff k C nd _).mpr rfl

theorem fourthKInvariant_eq (s : (normalizedFrame k C nd).Section) :
    fourthKInvariant k C nd = s.κ₄ (BrauerPicard.pentagon k C) :=
  (picardSection k C nd).κ₄_eq _ s

/-- The transgression property on the full Picard nerve with all sector
representatives. The data of a labelled simplex consist equivalently of
an actual Picard simplex and arbitrary names for its edges, by
`PicardModule.labelledEquiv`. -/
def IsFourthKInvariant (κ : FourthCohomology (BraidedAut k C) kˣ) : Prop :=
  letI := monoidal k C nd
  letI := boundaryMonoidal k C nd
  letI := (E).inverseMonoidal
  PicardModule.IsFourthKInvariant nd (E).inverse κ

/-- Transgression holds for all choices of sectors, products and
reassociations in the weakly unital Picard nerve. -/
theorem isFourthKInvariant : IsFourthKInvariant k C nd (fourthKInvariant k C nd) := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  let := (E).inverseMonoidal
  exact isFourthKInvariant_of_normalized (nd := nd) (F := (E).inverse)
    (normalized_isFourthKInvariant k C nd)

/-- Testing on actual coherent simplices determines the universal class
uniquely, without choosing or specifying any group action. -/
theorem isFourthKInvariant_iff (κ : FourthCohomology (BraidedAut k C) kˣ) :
    IsFourthKInvariant k C nd κ ↔ κ = fourthKInvariant k C nd := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  let := (E).inverseMonoidal
  constructor
  · intro h
    have h₁ : PicardModule.IsFourthKInvariant nd (E).inverse κ := h
    have h₂ : PicardModule.IsFourthKInvariant nd (E).inverse (fourthKInvariant k C nd) :=
      isFourthKInvariant k C nd
    exact h₁.eq.trans h₂.eq.symm
  · rintro rfl
    exact isFourthKInvariant k C nd

end CatLib.BraidedAut
