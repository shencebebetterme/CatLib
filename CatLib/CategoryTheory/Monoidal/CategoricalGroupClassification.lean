/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:00:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupModelEquivalence
public import CatLib.CategoryTheory.Monoidal.CategoricalGroupReconstruction

/-! # Classification of categorical groups by cohomological triples

The corrected EGNO Theorem 2.11.5 compares two quotients. A triple stores
an actual third cohomology class. We choose a cocycle only to realize it as
a category, and show that *any* presentation with that class realizes the
same monoidal equivalence class. Existence of presentations is used only for
surjectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

universe u

/-- A categorical group with its monoidal structure. Objects and homs lie
in the same universe, as in the bar complex used for the classification. -/
structure CategoricalGroup where
  C : Type u
  [category : Category.{u} C]
  [monoidal : MonoidalCategory C]
  isCategoricalGroup : IsCategoricalGroup C

attribute [instance] CategoricalGroup.category CategoricalGroup.monoidal

namespace CategoricalGroup

/-- Monoidal equivalence on categorical groups. -/
def equivalenceRel : Setoid CategoricalGroup.{u} where
  r X Y := MonoidallyEquivalent X.C Y.C
  iseqv := ⟨fun X => MonoidallyEquivalent.refl X.C,
    fun h => h.symm, fun h k => h.trans k⟩

/-- The monoidal equivalence classes of categorical groups. -/
abbrev Classes := Quotient equivalenceRel.{u}

def classOf (X : CategoricalGroup.{u}) : Classes.{u} := Quotient.mk _ X

theorem classOf_eq_iff (X Y : CategoricalGroup.{u}) :
    X.classOf = Y.classOf ↔ MonoidallyEquivalent X.C Y.C :=
  Quotient.eq

end CategoricalGroup

/-- The triple `(G, A, ξ)`, with the action specifying the `G`-module structure
on `A` and `ξ ∈ H³(G,A)`. -/
structure CategoricalGroupTriple where
  G : Type u
  [group : Group G]
  A : Type u
  [commGroup : CommGroup A]
  ρ : G →* MulAut A
  ξ : groupCohomology (twistedCoefficients ρ) 3

attribute [instance] CategoricalGroupTriple.group CategoricalGroupTriple.commGroup

namespace CategoricalGroupPresentation

variable (P : CategoricalGroupPresentation.{u,u})

/-- Forget the cocycle representative, retaining its cohomology class. -/
def toTriple : CategoricalGroupTriple.{u} where
  G := P.G
  A := P.A
  ρ := P.ρ
  ξ := P.cocycle.cohomologyClass

/-- Bundle the monoidal groupoid associated to a presentation. -/
def toCategoricalGroup : CategoricalGroup.{u} where
  C := P.Model
  isCategoricalGroup := P.isCategoricalGroup

end CategoricalGroupPresentation

namespace CategoricalGroupTriple

variable (T S : CategoricalGroupTriple.{u})

/-- A cocycle chosen to realize the cohomology class. -/
def representative : T.G → T.G → T.G → T.A :=
  (exists_twistedThreeCocycle_of_class T.ρ T.ξ).choose

theorem cocycle : IsTwistedThreeCocycle T.ρ T.representative :=
  (exists_twistedThreeCocycle_of_class T.ρ T.ξ).choose_spec.choose

@[simp] theorem representative_class : T.cocycle.cohomologyClass = T.ξ :=
  (exists_twistedThreeCocycle_of_class T.ρ T.ξ).choose_spec.choose_spec

/-- A skeletal categorical group realizing the triple. -/
def realization : CategoricalGroup.{u} where
  C := CategoricalGroupModel T.ρ T.representative T.cocycle
  isCategoricalGroup := CategoricalGroupModel.isCategoricalGroup T.cocycle

/-- Equivalence of realizations detects exactly the corrected relation on triples. -/
theorem realization_classOf_eq_iff :
    T.realization.classOf = S.realization.classOf ↔
      EquivalentCategoricalGroupClasses T.ρ S.ρ T.ξ S.ξ := by
  rw [CategoricalGroup.classOf_eq_iff]
  simpa only [representative_class] using!
    CategoricalGroupModel.equivalent_iff T.cocycle S.cocycle

/-- The kernel relation is the corrected equivalence of triples, by
`realization_classOf_eq_iff`. -/
def equivalenceRel : Setoid CategoricalGroupTriple.{u} :=
  Setoid.ker (fun R => R.realization.classOf)

/-- Isomorphism classes of triples, allowing both groups and the action to vary. -/
abbrev Classes := Quotient equivalenceRel.{u}

def classOf : Classes.{u} := Quotient.mk _ T

theorem classOf_eq_iff :
    T.classOf = S.classOf ↔ EquivalentCategoricalGroupClasses T.ρ S.ρ T.ξ S.ξ :=
  Quotient.eq.trans (realization_classOf_eq_iff T S)

end CategoricalGroupTriple

/-- Realizing the triple of a presentation gives the same class, independently
of which representative was chosen during realization. -/
@[simp] theorem CategoricalGroupPresentation.realization_classOf
    (P : CategoricalGroupPresentation.{u,u}) :
    P.toTriple.realization.classOf = P.toCategoricalGroup.classOf := by
  apply (CategoricalGroup.classOf_eq_iff _ _).mpr
  apply (CategoricalGroupModel.equivalent_iff P.toTriple.cocycle P.cocycle).mpr
  rw [CategoricalGroupTriple.representative_class]
  exact (CategoricalGroupModel.equivalent_iff P.cocycle P.cocycle).mp
    (MonoidallyEquivalent.refl P.Model)

namespace CategoricalGroup

/-- Every categorical group is equivalent to the model of a cohomological triple. -/
theorem realization_surjective :
    Function.Surjective (fun T : CategoricalGroupTriple.{u} => T.realization.classOf) := by
  intro q
  obtain ⟨X, rfl⟩ := Quotient.exists_rep q
  obtain ⟨P, e⟩ := X.isCategoricalGroup.exists_presentation
  refine ⟨P.toTriple, ?_⟩
  exact P.realization_classOf.trans ((classOf_eq_iff P.toCategoricalGroup X).mpr e.symm)

/-- Realization induces the bijection of the authors' correction to EGNO 2.11.5. -/
def realizationEquiv : CategoricalGroupTriple.Classes.{u} ≃ Classes.{u} :=
  Setoid.quotientKerEquivOfSurjective _ realization_surjective

@[simp] theorem realizationEquiv_classOf (T : CategoricalGroupTriple.{u}) :
    realizationEquiv T.classOf = T.realization.classOf := rfl

@[simp] theorem realizationEquiv_presentation (P : CategoricalGroupPresentation.{u,u}) :
    realizationEquiv P.toTriple.classOf = P.toCategoricalGroup.classOf :=
  P.realization_classOf

/-- Computing the inverse on a presented group recovers its original triple. -/
@[simp] theorem realizationEquiv_symm_presentation
    (P : CategoricalGroupPresentation.{u,u}) :
    realizationEquiv.symm P.toCategoricalGroup.classOf = P.toTriple.classOf :=
  realizationEquiv.symm_apply_eq.mpr P.realization_classOf.symm

/-- Corrected EGNO 2.11.5, in the direction from categories to triples. -/
def classification : Classes.{u} ≃ CategoricalGroupTriple.Classes.{u} :=
  realizationEquiv.symm

/-- Extracting the object group, the module of unit automorphisms and the
associator on the skeleton computes the classification map. -/
@[simp] theorem classification_classOf (X : CategoricalGroup.{u}) :
    classification X.classOf = X.isCategoricalGroup.skeletonPresentation.toTriple.classOf := by
  apply realizationEquiv.symm_apply_eq.mpr
  rw [realizationEquiv_presentation]
  exact (classOf_eq_iff _ _).mpr X.isCategoricalGroup.reconstruction

/-- Equivalence can be checked on the triples extracted from the two categories. -/
theorem equivalent_iff (X Y : CategoricalGroup.{u}) :
    MonoidallyEquivalent X.C Y.C ↔
      let P := X.isCategoricalGroup.skeletonPresentation
      let Q := Y.isCategoricalGroup.skeletonPresentation
      EquivalentCategoricalGroupClasses P.ρ Q.ρ P.cocycle.cohomologyClass Q.cocycle.cohomologyClass := by
  rw [← classOf_eq_iff, ← classification.injective.eq_iff,
    classification_classOf, classification_classOf]
  exact CategoricalGroupTriple.classOf_eq_iff _ _

end CategoricalGroup
end CatLib
