module

public import CatLib.FusionCategory.Frobenius.ColoredLattice
public import CatLib.FusionCategory.Frobenius.BraidedField
public import CatLib.FusionCategory.Frobenius.ReferenceReduction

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

/-- The only representation-theoretic inputs needed here are the modular
spectral assertion and semisimplicity for pure braids on repeated objects. -/
theorem corollary45 (spec : Proposition41) (pure : PureBraids) :
    UniformBraidLattices.{u} C := by
  obtain ⟨K,hK,⟨M⟩⟩ := exists_split_braided_form C
  have h := braided_spectrum_of_proposition41 spec C
  refine ⟨K,hK,M,M.integralBraids (pure C) h,?_⟩
  intro I fin n w A sum S
  exact ⟨M.fieldForm w A S,fun N => N.hasLattice (pure C) h⟩

/-- Corollary 4.5 with precisely the external inputs of Theorem 1.1. -/
theorem corollary45_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) : UniformBraidLattices.{u} C :=
  corollary45 C (proposition41_of_references eg pure sec inj) pure

end CatLib.Frobenius.Palcoux
