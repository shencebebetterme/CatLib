/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.ModularExtension.MinimalClasses
public import CatLib.FusionCategory.ModularExtension.Sixteen.Classification
public import Mathlib.Order.Setoid.Basic

/-! # Forgetting unitarity for marked modular extensions

Equivalences preserve the marked braided embedding, but need not preserve the dagger.
Thus the setoid on unitary representatives comes from the existing minimal extension
quotient. Over super vector spaces every class has a unitary representative.

The projection to marked minimal extensions was moved from
`ModularExtension.Minimal.UnitaryGroup`, copyright 2026 shence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory

open CategoryTheory Sixteen

attribute [instance] ModularExtension.braided

universe u v

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B]

/-- Keep the original target, marking, and braiding while forgetting unitarity. -/
def ModularExtension.toMinimal (A : ModularExtension B) : MinimalExtension B :=
  MinimalExtension.ofFunctor A.ι A.isMinimalExtension

/-- Forget the unitary structure but retain the embedding of the base. -/
def ModularExtension.minimalClass (U : ModularExtension B) : MinimalMext B :=
  U.toMinimal.cls

/-- Classes of unitary modular extensions up to linear braided equivalence over the base. -/
abbrev Mext (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] :=
  Quotient (Setoid.ker (ModularExtension.minimalClass (B := B)))

/-- The marked class of a unitary extension. -/
def ModularExtension.cls (U : ModularExtension B) : Mext B := Quotient.mk _ U

/-- Equality in the unitary quotient is exactly equivalence over the base. -/
theorem Mext.mk_eq_iff {U V : ModularExtension B} :
    U.cls = V.cls ↔ LinearBraidedEquivalence.Over ℂ U.ι V.ι :=
  Quotient.eq.trans (MinimalMext.mk_eq_iff (M := U.toMinimal) (N := V.toMinimal))

/-- Forget the dagger and retain the marked minimal extension class. -/
def Mext.forget : Mext B → MinimalMext B :=
  Quotient.lift ModularExtension.minimalClass (fun _ _ h => h)

theorem Mext.forget_injective : Function.Injective (forget (B := B)) := by
  intro x y
  exact Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound h

theorem Mext.forget_eq_iff (U : ModularExtension B) (E : MinimalExtension B) :
    forget U.cls = E.cls ↔ LinearBraidedEquivalence.Over ℂ U.ι E.ι :=
  MinimalMext.mk_eq_iff (M := U.toMinimal) (N := E)

/-- Every minimal extension of super vector spaces is equivalent, over the base, to
the standard unitary realization of its braiding invariant. -/
theorem IsMinimalExtension.exists_modularExtension_sVec
    {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] {ι : SVec ℂ ⥤ M} [ι.Braided] (h : IsMinimalExtension ι) :
    ∃ U : ModularExtension (SVec ℂ), LinearBraidedEquivalence.Over ℂ U.ι ι := by
  obtain ⟨ξ, hξ⟩ := h.exists_isInvariant
  let z : {ξ : ℂ // ξ ^ 16 = 1} := ⟨ξ, h.pow_sixteen_of_isInvariant hξ⟩
  exact ⟨std z, HasType.isEquivalentExtension (std z).isMinimalExtension h
    (hasType_std z) (h.hasType hξ)⟩

/-- Forgetting unitarity identifies both sets of marked classes over super vector spaces. -/
def Mext.equivMinimalSVec : Mext (SVec ℂ) ≃ MinimalMext (SVec ℂ) :=
  Setoid.quotientKerEquivOfSurjective ModularExtension.minimalClass (by
    intro x
    induction x using Quotient.ind with
    | _ E =>
      obtain ⟨U, h⟩ := E.isMinimalExtension.exists_modularExtension_sVec
      exact ⟨U, Quotient.sound h⟩)

/-- The comparison sends a unitary class to precisely the class of its marked embedding. -/
theorem Mext.equivMinimalSVec_apply_eq_iff (U : ModularExtension (SVec ℂ))
    (E : MinimalExtension (SVec ℂ)) :
    equivMinimalSVec U.cls = E.cls ↔ LinearBraidedEquivalence.Over ℂ U.ι E.ι :=
  forget_eq_iff U E

end CatLib.TensorCategory
