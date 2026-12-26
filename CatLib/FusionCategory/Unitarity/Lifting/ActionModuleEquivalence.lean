/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Module equivalences between C*-module categories are isomorphic to unitary module equivalences.
-/
public import CatLib.FusionCategory.Unitarity.Lifting.ActionEquivalence
public import CatLib.TensorCategory.UnitaryEquivalence

@[expose] public section
open CatLib
/-!
# Module equivalences of C*-module categories

The form for `CatLib.TensorCategory.IsUnitaryModuleCategory` of the unitarisation of module functors: a
`ℂ`-linear module equivalence is isomorphic, by a module natural isomorphism, to a module
equivalence that commutes with the daggers and has unitary lineators.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace CatLib.TensorCategory

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C] [IsUnitaryFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [DaggerLinear M] [IsUnitaryModuleCategory C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
  [DaggerCategory N] [DaggerLinear N] [IsUnitaryModuleCategory C N]

/-- **A linear module equivalence of C*-module categories is isomorphic, as a module functor, to
a unitary module equivalence.** -/
theorem exists_iso_unitary_leftLinear_of_isEquivalence (F : M ⥤ N) [F.LeftLinear C] [F.Additive]
    [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (i : F ≅ G), G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧
      CatLib.Unitary.PreservesDagger G ∧
      (∀ (c : C) (m : M), dagger (μₗ G c m) = δₗ G c m) ∧
      ∀ (c : C) (m : M), μₗ F c m ≫ i.hom.app (c ⊙ₗ m) = c ⊴ₗ i.hom.app m ≫ μₗ G c m := by
  have := IsUnitaryModuleCategory.positive (C := C) (M := M)
  have := IsUnitaryModuleCategory.positive (C := C) (M := N)
  obtain ⟨G, hGl, i, hadd, hlin, hdag, hμ, hnat⟩ := exists_iso_unitary_leftLinear (C := C) F
  exact ⟨G, hGl, i, Functor.isEquivalence_of_iso i, hadd, hlin, hdag, hμ, hnat⟩

end CatLib.TensorCategory
