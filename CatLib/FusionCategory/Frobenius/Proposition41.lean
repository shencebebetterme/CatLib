/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:19:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HighPureCharacters
public import CatLib.FusionCategory.Frobenius.CenterCharacters

/-! # Proposition 4.1 and the high-content reduction

The spectral assertion in §4 is equivalent to a trace condition on
pure braids, with unit source and one label per simple class. The
implications below supply all finite-place power estimates from this
condition. See `proposition41_of_references` for the geometric hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory ColoredBraid

/-- Proposition 4.1, with an arbitrary finite family of simple colors
and a word in that family. -/
def Proposition41 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C), r.IsModular ℂ → SimpleSpectrum C

/-- The threshold may depend on the modular category. -/
def HighPure : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C), r.IsModular ℂ →
      HighPureCharacters (SimpleClass.rep (C := C))

theorem proposition41_iff : Proposition41 ↔ RecoupledCenter.ModularSpectrum :=
  ⟨fun h C _ _ _ r hr => simple_iff.mp (h C r hr),
    fun h C _ _ _ r hr => simple_iff.mpr (h C r hr)⟩

theorem highPure_iff : HighPure ↔ Proposition41 := by
  rw [proposition41_iff]
  constructor
  · intro h C _ _ _ r hr
    let := SimpleClass.fintype ℂ C
    exact high_pure_iff.mp (h C r hr)
  · exact fun h C _ _ _ _ r hr => high_pure_iff.mpr (h C r hr)

/-- The direct route in v4 §8.2. The contractive diagonal gives the
spherical quotient at each place, before any power bounds are formed. -/
theorem divisibility_of_proposition41 (h : Proposition41)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  RecoupledCenter.character_divisibility
    (RecoupledCenter.characters_of_modular (proposition41_iff.mp h)) C

theorem central_bounds_of_proposition41 (h : Proposition41) : AllCentralBounds :=
  RecoupledCenter.character_bounds (RecoupledCenter.characters_of_modular (proposition41_iff.mp h))

theorem central_bounds_of_highPure (h : HighPure) : AllCentralBounds :=
  central_bounds_of_proposition41 (highPure_iff.mp h)

end CatLib.Frobenius.Palcoux
