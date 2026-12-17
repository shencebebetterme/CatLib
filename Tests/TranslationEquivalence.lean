/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:30:13 +08:00
-/
import CatLib.FusionCategory.Morita.TranslationEquivalence
import CatLib.TensorCategory.Module.CentralProduct

/-! # Changing comparisons by bimodule autoequivalences -/

open CategoryTheory MonoidalCategory MonoidalOpposite CatLib
open CatLib.FiniteSemisimpleBimoduleCategory
open scoped MonoidalLeftAction
attribute [local instance] FiniteSemisimpleBimoduleCategory.linearModule
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D} (h : M.HasInverse)
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal] (a b : CentralTranslationComparison M.carrier F)

example : ∃! s : TensorIdentityAut (Center C), ∀ Z m,
    (a.iso Z m).hom = (s.app Z).f ⊵ₗ m ≫ (b.iso Z m).hom := h.translation_difference a b

example : ∃ T : BimoduleCategoryEquivalence C D M.carrier M.carrier,
    a.PreservedBy b T.functor ∧ ∀ U : BimoduleCategoryEquivalence C D M.carrier M.carrier,
      a.PreservedBy b U.functor → Nonempty (T.functor ≅ U.functor) := by
  obtain ⟨T,hT⟩ := h.exists_translation_equivalence a b
  exact ⟨T, hT, fun _ hU => h.translation_equivalence_unique hT hU⟩

#print axioms BimoduleTensorProduct.exists_central_comparison_on_pure
#print axioms CentralTranslationComparison.PreservedBy.of_iso
#print axioms CentralTranslationComparison.PreservedBy.comp
#print axioms centralActionIso_monodromy
#print axioms centralEndofunctor_preserves_iff_monodromy
#print axioms TensorIdentityAut.existsUnique_of_fullyFaithful
#print axioms HasInverse.translation_difference
#print axioms HasInverse.exists_translation_equivalence
#print axioms HasInverse.translation_equivalence_unique
#print axioms HasInverse.translation_equivalence_trivial
