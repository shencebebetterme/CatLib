/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:05:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.TensorCategory.Module.Reconstruction

/-! # Generators for module categories (EGNO §§7.6 and 7.10) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction

/-- EGNO 7.6.2. Exactness supplies enough projectives. A finite sum of
presentations of the simples then gives the required projective separator. -/
theorem finiteAbelian_of_exactModuleAction (k : Type*) [Field k] {C M : Type*}
    [Category* C] [MonoidalCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [Linear k M] [Finite (SimpleClass M)]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (h : IsExactModuleAction C M) :
    FiniteAbelianCategory k M := by
  let := enoughProjectives_of_exactModuleAction C M k h
  obtain ⟨P, _, sep⟩ := LocallyFinite.exists_projective_separator (C := M) k
  exact FiniteAbelianCategory.ofProjectiveSeparator k P sep

namespace ModuleInternalHom
universe u v w
variable {C : Type u} {M : Type w} [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
    [MonoidalLeftAction C M] {m : M} {H : M → C} (h : ∀ n, ModuleInternalHom C m n (H n))

/-- An epimorphism from any translate of `m` factors through evaluation. -/
theorem epi_eval_of_generator (gen : ∀ n : M, ∃ (X : C) (f : X ⊙ₗ m ⟶ n), Epi f)
    (n : M) : Epi (h n).eval := by
  obtain ⟨X, f, hf⟩ := gen n
  let t := (h n).homEquiv.symm f
  exact epi_of_epi_fac (show t ⊵ₗ m ≫ (h n).eval = f from
    ((h n).homEquiv_eq t).symm.trans ((h n).homEquiv.apply_symm_apply f))

/-- EGNO 7.10.1. Right exactness of the internal Hom and generation by
quotients of translates suffice for module reconstruction. -/
def reconstructionOfGenerator [RightRigidCategory C] [Abelian C] [Abelian M]
    [PreservesFiniteColimits (functor h)]
    (gen : ∀ n : M, ∃ (X : C) (f : X ⊙ₗ m ⟶ n), Epi f) :
    ModuleEquivalence C M (RightModules (endAlgebra (h m)).X) := by
  let := epi_eval_of_generator h gen
  let := faithful_of_epi_eval h
  exact { toModuleFunctor := comparisonModuleFunctor h
          isEquivalence := (reconstructionOfFaithful h).isEquivalence_functor }

end ModuleInternalHom
end CatLib
