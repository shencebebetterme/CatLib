/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:22:42 +08:00
-/
module

public import CatLib.Classification.RankFour.Braiding.EvenParts
public import CatLib.Classification.RankFour.Braiding.Exceptional
public import CatLib.Classification.RankFour.Braiding.NearGroup
public import CatLib.Models.TambaraYamagami.CatalogBraidings

/-! # The seven rank-four fusion rules which cannot support braidings

The obstruction concerns every realization of the based ring and does not
require a choice of ribbon structure or a positivity hypothesis.
-/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u v

/-- The sublist of the rank-four catalogue admitting a braided realization. -/
def braidAllowed : Model → Bool
  | .kleinFour | .fibonacciTimesC2 | .repD10 | .adjointSU2Level6
  | .fibonacciSquared | .adjointSU2Level7 | .cyclicFour | .repA4 => true
  | _ => false

theorem braidAllowed_count :
    (Finset.univ.filter fun m : Model => m.braidAllowed).card = 8 := by decide

variable (m : Model)

/-- Necessity, in arbitrary object and morphism universes. -/
theorem braidAllowed_of_realization (P : BraidedRealization ℂ m.table_laws) :
    m.braidAllowed = true := by
  cases m <;> try rfl
  case tambaraYamagamiC3 => exact (TambaraYamagami.cyclicThree_no_braided.false P).elim
  case evenPartSPrime =>
    exact ((evenPartSPrime_no_braiding P.labels P.table_eq).false P.braiding).elim
  case evenPart2D2 =>
    exact ((evenPart2D2_no_braiding P.labels P.table_eq).false P.braiding).elim
  case haagerupH1 =>
    exact ((haagerupH1_no_braiding P.labels P.table_eq).false P.braiding).elim
  case adjointE8 =>
    exact ((adjointE8_no_braiding P.labels P.table_eq).false P.braiding).elim
  case nearGroupC3Three =>
    exact ((nearGroupC3Three_no_braiding P.labels P.table_eq).false P.braiding).elim
  case nearGroupC3Six =>
    exact ((nearGroupC3Six_no_braiding P.labels P.table_eq).false P.braiding).elim

theorem no_braided_realization (excluded : m.braidAllowed = false) :
    IsEmpty (BraidedRealization.{u,v} ℂ m.table_laws) :=
  ⟨fun P => Bool.false_ne_true (excluded.symm.trans (m.braidAllowed_of_realization P))⟩

theorem no_ribbon_realization (excluded : m.braidAllowed = false) :
    IsEmpty (RibbonRealization.{u,v} ℂ m.table_laws) :=
  ⟨fun P => (m.no_braided_realization excluded).false P.toBraidedRealization⟩

variable {m} {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem braidAllowed_of_represents [BraidedCategory C] (h : m.Represents C) :
    m.braidAllowed = true := by
  obtain ⟨id⟩ := h
  exact m.braidAllowed_of_realization { C := C, identification := id }

/-- Excluding a row rules out braidings on each realization of that row. -/
theorem no_braiding_of_represents (h : m.Represents C) (excluded : m.braidAllowed = false) :
    IsEmpty (BraidedCategory C) :=
  ⟨fun _ => Bool.false_ne_true (excluded.symm.trans (braidAllowed_of_represents h))⟩

end CatLib.RankFour.Model
