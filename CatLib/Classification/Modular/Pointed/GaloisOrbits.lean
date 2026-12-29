/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:11:43 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisEntry
public import CatLib.Classification.Modular.Pointed.GaloisModels

/-! # Conjugacy of the pointed models of rank two through five -/

@[expose] public section
namespace CatLib.LowRankPointed.Shape
open FusionTable RibbonRealization LowRankModular

variable (s : Shape)

/-- An orbit test for arbitrary ribbon realizations via their unique
signed metric-group parameters. -/
theorem ribbon_orbit_eq (x y : Quotient (modularSetoid.{1,0} s.rule.entry.laws)) :
    RibbonOrbit s.rule.entry.laws x y ↔
      s.signOrbit (s.ribbonParameters.symm x) = s.signOrbit (s.ribbonParameters.symm y) := by
  obtain ⟨a,rfl⟩ := s.ribbonParameters.surjective x
  obtain ⟨b,rfl⟩ := s.ribbonParameters.surjective y
  rw [s.ribbon_orbit_iff,s.signOrbit_iff,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- Discarding all ribbon signs gives the corresponding test on braided classes. -/
theorem braided_orbit_eq (x y : Quotient (underlyingBraidedSetoid.{1,0} s.rule.entry.laws)) :
    BraidedOrbit s.rule.entry.laws x y ↔
      s.formOrbit (s.braidedParameters.symm x) = s.formOrbit (s.braidedParameters.symm y) := by
  obtain ⟨a,rfl⟩ := s.braidedParameters.surjective x
  obtain ⟨b,rfl⟩ := s.braidedParameters.surjective y
  rw [s.braided_orbit_iff,s.formOrbit_iff,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem orbits : EntryOrbits s.rule.entry s.formOrbitSizes s.signOrbitSizes := by
  constructor
  · apply OrbitSizes.congr s.braidedParameters.symm _ s.formOrbit_sizes
    intro x y
    rw [s.braided_orbit_eq,s.formOrbit_iff]
  · apply OrbitSizes.congr s.ribbonParameters.symm _ s.signOrbit_sizes
    intro x y
    rw [s.ribbon_orbit_eq,s.signOrbit_iff]

end CatLib.LowRankPointed.Shape
