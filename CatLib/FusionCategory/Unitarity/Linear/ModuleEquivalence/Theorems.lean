/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Module.Transformation
public import CatLib.FusionCategory.Unitarity.Lifting.ActionModuleEquivalence
public import CatLib.FusionCategory.Unitarity.Linear.ModuleEquivalence

@[expose] public section
open CatLib
/-!
# Proof of the uniqueness of unitary module structures

Strong lineators force additivity and complex linearity. A unitary model
of a module functor is obtained by averaging the positive squares of the
lineators after making the underlying functor a dagger functor. Equivalences
are preserved along the resulting natural isomorphism.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- A module equivalence of unitary module categories over a unitary fusion category is
isomorphic, by a module natural isomorphism, to a unitary one; so module equivalent unitary
module categories are unitarily module equivalent.

The underlying conjugation uses `exists_isDaggerFunctor_conjFunctor`.
`actionMetric_covariant` follows from the sliding lemma and
`unitary_lineators_of_dagger` supplies the positive automorphism that
corrects the module structure. The independent logarithmic coboundary
theorem for action cocycles remains available in `Lifting.ActionCocycle`.
-/
theorem exists_moduleIso_isUnitaryModuleEquivalence_proved {C : Type u₀} [Category.{v₀} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C]
    [IsUnitaryFusion C] {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [DaggerLinear M] [MonoidalLeftAction C M] [IsUnitaryModuleCategory C M] {N : Type u₂}
    [Category.{v₂} N] [Preadditive N] [Linear ℂ N] [DaggerCategory N] [DaggerLinear N] [MonoidalLeftAction C N]
    [IsUnitaryModuleCategory C N] :
    (∀ (F : M ⥤ N) [F.LeftLinear C] [F.IsEquivalence],
      ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (η : F ≅ G),
        IsUnitaryModuleEquivalence C G ∧ IsModuleNatTrans C η.hom) ∧
    ((∃ (F : M ⥤ N) (_ : F.LeftLinear C), F.IsEquivalence) →
      ∃ (G : M ⥤ N) (_ : G.LeftLinear C), IsUnitaryModuleEquivalence C G) := by
  refine ⟨fun F _ _ => exists_iso_unitary_leftLinear_of_isEquivalence (C := C) F, ?_⟩
  rintro ⟨F, _, _⟩
  obtain ⟨G, hGl, _, hG, _⟩ := exists_iso_unitary_leftLinear_of_isEquivalence (C := C) F
  exact ⟨G, hGl, hG⟩

end CatLib.TensorCategory
