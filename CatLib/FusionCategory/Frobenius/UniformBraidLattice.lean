/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:16:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredLattice
public import CatLib.FusionCategory.Frobenius.BraidedField
public import CatLib.FusionCategory.Frobenius.ReferenceReduction
public import CatLib.FusionCategory.Frobenius.UnitarySplitting

/-! # Integral braid representations over one number field

Burciu–Palcoux–Shen, Corollary 4.5. The field and split braided form
are chosen before the palette, word and source. The statement covers
nonsimple letters and, more generally, arbitrary sources.
-/

public section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory Limits External ColoredBraid

universe u
variable (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C]

/-- The first conclusion concerns the actual Hom spaces in the split
category. The second realizes each complex word and asserts integrality
for *every* model of the representation over the chosen field. -/
def UniformBraidLattices : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (M : SplitBraidedForm K C),
    SplitBraidedForm.IntegralBraids.{u} M ∧
    ∀ {I : Type u} [Finite I] {n : ℕ} (w : Fin n → I) (A : I → C)
      [HasBiproduct A] (S : C),
      Nonempty (FieldForm K w A S) ∧ ∀ N : FieldForm K w A S, FullLattice N.ρ

/-- It suffices to verify the spectrum and splitting in the given category. -/
theorem uniform_of_splitting (h : MonochromaticBraidSpectrum ℂ C)
    (ss : Disk.Slots.PureSplitting C) :
    UniformBraidLattices.{u} C := by
  obtain ⟨K,hK,⟨M⟩⟩ := exists_split_braided_form C
  refine ⟨K,hK,M,M.integralBraids ss h,?_⟩
  intro I fin n w A sum S
  exact ⟨M.fieldForm w A S,fun N => N.hasLattice ss h⟩

/-- The only representation-theoretic inputs needed here are the modular
spectral assertion and semisimplicity for pure braids on repeated objects. -/
theorem corollary45 (spec : Proposition41) (pure : PureBraids) :
    UniformBraidLattices.{u} C :=
  uniform_of_splitting C (braided_spectrum_of_proposition41 spec C) (pure C)

/-- For unitary modular categories the dagger supplies both splitting
steps, in the spectral estimate and in passage to a lattice. -/
theorem corollary45_unitary {M : Type 1} [Category.{0} M] [UnitaryBraidedFusionCategory M]
    (r : RibbonStructure M) (hr : r.IsModular ℂ)
    (eg : EsnaultGroechenig) (sec : OrderedForms) (inj : OrderedBoundary) :
    UniformBraidLattices.{u} M :=
  uniform_of_splitting M (simple_iff.mp (proposition41_unitary r hr eg sec inj))
    (Disk.Slots.unitary_pure_splitting M)

/-- Corollary 4.5 with precisely the external inputs of Theorem 1.1. -/
theorem corollary45_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) : UniformBraidLattices.{u} C :=
  corollary45 C (proposition41_of_references eg pure sec inj) pure

end CatLib.Frobenius.Palcoux
