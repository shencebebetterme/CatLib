/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:34:52 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SeparatedEquivalence
public import CatLib.TensorCategory.Module.DirectSum
public import CatLib.TensorCategory.Module.SerreSubcategory

/-! # Internal and external sums of module categories (EGNO 7.3.6, 7.6.7)

For two stable full subcategories the canonical sum functor is a module
functor. Its lineator is the biproduct comparison for the additive action.
If two disjoint Serre classes split every object, this functor identifies
their external direct sum with the ambient module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleDirectSum

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped CatLib.AbelianProduct CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] {S T : ObjectProperty M}
    (cS : IsModuleSubcategory C S) (cT : IsModuleSubcategory C T)

/-- The canonical comparison from the translate of a sum to the sum of the
translates. The lax coherence identities require no additivity assumption. -/
@[instance_reducible] def sumFunctorLaxLeftLinear :
    letI := fullSubcategoryAction S cS
    letI := fullSubcategoryAction T cT
    (sumFunctor S T).LaxLeftLinear C := by
  letI := fullSubcategoryAction S cS
  letI := fullSubcategoryAction T cT
  exact {
    μₗ := fun X p => biprod.lift (X ⊴ₗ biprod.fst) (X ⊴ₗ biprod.snd)
    μₗ_naturality_left := by
      intro X Y f p
      change (f ⊵ₗ (p.1.obj ⊞ p.2.obj)) ≫ biprod.lift _ _ =
        biprod.lift _ _ ≫ biprod.map (f ⊵ₗ p.1.obj) (f ⊵ₗ p.2.obj)
      apply biprod.hom_ext <;> simp [action_exchange, sumFunctor]
    μₗ_naturality_right := by
      intro X p q f
      change X ⊴ₗ biprod.map f.1.hom f.2.hom ≫ biprod.lift _ _ =
        biprod.lift _ _ ≫ biprod.map (X ⊴ₗ f.1.hom) (X ⊴ₗ f.2.hom)
      apply biprod.hom_ext <;>
        simp only [Category.assoc, biprod.map_fst, biprod.map_snd, biprod.lift_fst,
          biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← actionHomRight_comp]
    μₗ_associativity := by
      intro X Y p
      change biprod.lift _ _ ≫ biprod.map (αₗ X Y p.1.obj).hom (αₗ X Y p.2.obj).hom =
        (αₗ X Y (p.1.obj ⊞ p.2.obj)).hom ≫ X ⊴ₗ biprod.lift _ _ ≫ biprod.lift _ _
      apply biprod.hom_ext <;>
        simp only [Category.assoc, biprod.map_fst, biprod.map_snd, biprod.lift_fst,
          biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, ← actionHomRight_comp,
          tensor_actionHomRight, Iso.inv_hom_id, Category.comp_id, sumFunctor]
    μₗ_unitality := by
      intro p
      change (λₗ[C] (p.1.obj ⊞ p.2.obj)).hom =
        biprod.lift _ _ ≫ biprod.map (λₗ[C] p.1.obj).hom (λₗ[C] p.2.obj).hom
      apply biprod.hom_ext <;> simp [sumFunctor] }

section Additive
variable [∀ X : C, (actionLeft M X).Additive]

/-- Additivity of the action makes the biproduct comparison invertible. -/
def sumModuleFunctor :
    letI := fullSubcategoryAction S cS
    letI := fullSubcategoryAction T cT
    ModuleFunctor C (S.FullSubcategory × T.FullSubcategory) M := by
  letI := fullSubcategoryAction S cS
  letI := fullSubcategoryAction T cT
  letI := sumFunctorLaxLeftLinear cS cT
  letI (X : C) (p : S.FullSubcategory × T.FullSubcategory) :
      IsIso (Functor.LaxLeftLinear.μₗ (sumFunctor S T) X p) :=
    inferInstanceAs (IsIso ((actionLeft M X).mapBiprod p.1.obj p.2.obj).hom)
  letI := ModuleInternalHom.leftLinearOfIsIso (C := C) (sumFunctor S T)
  exact ⟨sumFunctor S T⟩

variable [S.IsSerreClass] [T.IsSerreClass]
    (disj : ∀ X, S X → T X → IsZero X)
    (split : ∀ X, ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B))

/-- The direct sum of two disjoint stable Serre classes splitting every
object is module equivalent to the ambient category. -/
def separatedEquivalence :
    letI := fullSubcategoryAction S cS
    letI := fullSubcategoryAction T cT
    ModuleEquivalence C (S.FullSubcategory × T.FullSubcategory) M := by
  letI := fullSubcategoryAction S cS
  letI := fullSubcategoryAction T cT
  exact { sumModuleFunctor cS cT with
    isEquivalence := sumFunctor_isEquivalence disj split }

end Additive

variable [S.IsSerreClass] [T.IsSerreClass]

/-- For a linear module category this equivalence is also linear over the
ground field, with the given biproduct formula on objects. -/
theorem exists_separatedEquivalence (k : Type*) [Field k] [Abelian C] [Linear k C] [Linear k M]
    [LinearModuleCategory C M k] (cS : IsModuleSubcategory C S) (cT : IsModuleSubcategory C T)
    (disj : ∀ X, S X → T X → IsZero X)
    (split : ∀ X, ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B)) :
    letI := fullSubcategoryAction S cS
    letI := fullSubcategoryAction T cT
    ∃ E : ModuleEquivalence C (S.FullSubcategory × T.FullSubcategory) M,
      E.toFunctor.Linear k ∧ ∀ p, Nonempty (E.toFunctor.obj p ≅ p.1.obj ⊞ p.2.obj) := by
  let := fullSubcategoryAction S cS
  let := fullSubcategoryAction T cT
  exact ⟨separatedEquivalence cS cT disj split, sumFunctor_linear k S T, fun p => ⟨Iso.refl _⟩⟩

end CatLib.ModuleDirectSum
