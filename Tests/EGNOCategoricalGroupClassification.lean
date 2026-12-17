/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:01:41 +08:00
-/
import CatLib.CategoryTheory.Monoidal.CategoricalGroupClassification

open CategoryTheory CatLib

universe u v

example (X Y : CategoricalGroup.{u}) :
    X.classOf = Y.classOf ↔ MonoidallyEquivalent X.C Y.C :=
  X.classOf_eq_iff Y

example (T S : CategoricalGroupTriple.{u}) :
    T.classOf = S.classOf ↔ EquivalentCategoricalGroupClasses T.ρ S.ρ T.ξ S.ξ :=
  T.classOf_eq_iff S

example : Nonempty (CategoricalGroupTriple.Classes.{u} ≃ CategoricalGroup.Classes.{u}) :=
  ⟨CategoricalGroup.realizationEquiv⟩

example (P : CategoricalGroupPresentation.{u,u}) :
    CategoricalGroup.realizationEquiv P.toTriple.classOf =
      P.toCategoricalGroup.classOf := by simp

example (P : CategoricalGroupPresentation.{u,u}) :
    CategoricalGroup.realizationEquiv.symm P.toCategoricalGroup.classOf =
      P.toTriple.classOf := by simp

example (X : CategoricalGroup.{u}) :
    CategoricalGroup.classification X.classOf =
      X.isCategoricalGroup.skeletonPresentation.toTriple.classOf :=
  X.classification_classOf

example {C : Type u} [Category.{v} C] [MonoidalCategory C] (h : IsCategoricalGroup C) :
    ∃ P : CategoricalGroupPresentation.{u,v}, MonoidallyEquivalent C P.Model :=
  h.exists_presentation

#print axioms IsCategoricalGroup.associatorScalar_cocycle
#print axioms IsCategoricalGroup.toModel_monoidal
#print axioms IsCategoricalGroup.reconstruction
#print axioms CategoricalGroup.classification
#print axioms CategoricalGroup.classification_classOf
#print axioms CategoricalGroup.equivalent_iff
#print axioms CategoricalGroup.classOf_eq_iff
#print axioms CategoricalGroupTriple.classOf_eq_iff
#print axioms CategoricalGroupPresentation.realization_classOf
#print axioms CategoricalGroup.realization_surjective
#print axioms CategoricalGroup.realizationEquiv
#print axioms CategoricalGroup.realizationEquiv_presentation
#print axioms CategoricalGroup.realizationEquiv_symm_presentation
