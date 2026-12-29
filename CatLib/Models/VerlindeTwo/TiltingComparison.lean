/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:25:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.ChangeMonoidal
public import CatLib.Models.VerlindeTwo.TraceCategory
public import CatLib.Models.SlTwo.QuantumFusion

/-! # The level-two tensor envelope and the fundamental tilting category

The three letters are the Weyl modules of highest weights zero, one
and two. The fundamental family already contains the first two, and
its second tensor power splits off the third by the upper channel.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory QuantumSL2 Weight
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "u" => parameter hq

theorem levelTwoRoot : IsPrimitiveRoot (((u) : k) ^ 2) (2 + 2) :=
  hq.pow_of_dvd (p := 2) (by decide) (by decide)

/-- Every alcove generator has a presentation using just the fundamental
module and the tensor unit. -/
def alcoveRefines : Generators.Refines (alcoveGenerators hq) (fundamental u) where
  parameter := rfl
  letter a := by
    change Generators.Envelope (fundamental u) (dividedAction hq a)
    rw [dividedAction_eq_weyl]
    exact Weyl.presentation (levelTwoRoot hq) _ (by have := highest_le_two a; omega)

/-- The two letters of the fundamental family already occur in the alcove. -/
def fundamentalRefines : Generators.Refines (fundamental u) (alcoveGenerators hq) where
  parameter := rfl
  letter a := by
    change Bool at a
    cases a with
    | false =>
      change Generators.Envelope (alcoveGenerators hq) (trivial k)
      rw [← Weyl.moduleData_zero u]
      change Generators.Envelope (alcoveGenerators hq) (Weyl.moduleData u (highest vacuum))
      rw [← dividedAction_eq_weyl]
      exact (Summand.alcove hq vacuum).presentation
    | true =>
      change Generators.Envelope (alcoveGenerators hq) (std u)
      rw [← Weyl.moduleData_one u (parameter_ne_inv hq)]
      change Generators.Envelope (alcoveGenerators hq) (Weyl.moduleData u (highest spin))
      rw [← dividedAction_eq_weyl]
      exact (Summand.alcove hq spin).presentation

/-- Linear monoidal comparison before projection. Both functors act as
the identity on the matrices of intertwining maps. -/
abbrev tiltingEquivalence : Summand hq ≌ Tilting u :=
  Generators.Summand.changeEquivalence (alcoveRefines hq) (fundamentalRefines hq)

/-- The comparison identifies the level-two object with the corresponding
Weyl summand, including its integral divided powers. -/
def tiltingGeneratorIso (a : Weight) :
    (tiltingEquivalence hq).functor.obj (Summand.alcove hq a) ≅
      Weyl.tilting (levelTwoRoot hq) (highest a) (by have := highest_le_two a; omega) :=
  Weyl.changePresentation
    ((Summand.alcove hq a).presentation.change (alcoveRefines hq))
    (Weyl.presentation (levelTwoRoot hq) _ (by have := highest_le_two a; omega))
    (dividedAction_eq_weyl hq a)

/-- The induced linear equivalence of the actual quantum trace quotients. -/
abbrev tiltingQuotientEquivalence : Summand.Quotient hq ≌ Tilting.Quotient u :=
  Generators.Summand.changeQuotientEquivalence (alcoveRefines hq) (fundamentalRefines hq)

/-- Projection commutes with the comparison, on objects and on morphisms. -/
theorem project_tilting :
    Summand.project hq ⋙ (tiltingQuotientEquivalence hq).functor =
      (tiltingEquivalence hq).functor ⋙ Tilting.project u := rfl

/-- The generator comparison survives projection. -/
def quotientGeneratorIso (a : Weight) :
    (tiltingQuotientEquivalence hq).functor.obj ((Summand.project hq).obj (Summand.alcove hq a)) ≅
      Weyl.image (levelTwoRoot hq) (highest a) (by have := highest_le_two a; omega) :=
  (Tilting.project u).mapIso (tiltingGeneratorIso hq a)

end CatLib.VerlindeTwo
