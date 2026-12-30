/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Bicategory.HomModule.Condensed
public import CatLib.CategoryTheory.Bicategory.HomModule.EssSurj
public import CatLib.CategoryTheory.Bicategory.HomModule.Linear
public import CatLib.TwoCategory.Biequivalence

/-! # Linear reconstruction by semisimple module categories

Douglas–Reutter, Theorem 1.4.9. The objects, 1-cells and 2-cells of the
source bicategory can live in independent universes. Every object is a
condensation of a single generator. The comparison out of this generator
is locally an equivalence, and splitting separable monads at the generator
gives essential surjectivity on module categories.
-/

@[expose] public section
attribute [local instance] CategoryTheory.MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction
universe w w' v u

namespace CategoryTheory.Bicategory
open CatLib CatLib.TwoCategory

/-- Reconstruction at any chosen object from which all others condense.
In particular the generator need not list the simple objects without repetitions. -/
theorem homModulePseudofunctor_isBiequivalence_of_condensations
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    (hB : IsFiniteSemisimpleTwoCategory B k) (a : B) (ha : ∀ b, Nonempty (Condensation a b)) :
    let := hB.toLocallyFiniteSemisimple
    let := LocallyFiniteSemisimple.bicategoryLocallyLinear (B := B) k
    let := EndCat.monoidalPreadditive (a := a) k
    let := EndCat.monoidalLinear (a := a) k
    IsBiequivalence (homModulePseudofunctor k (hB.homSemisimple a)) := by
  intro _ _ _ _
  let := EndCat.isMultifusion (hB.homSemisimple a a) hB.adjoints.both
  constructor
  · intro b c
    let t := (ha b).some.retraction
    exact homModulePseudofunctor_mapFunctor_isEquivalence k (hB.homSemisimple a)
      t.i t.r t.retract (hB.homSemisimple b c).1.toIsIdempotentComplete
  · exact IsFiniteSemisimpleTwoCategory.exists_homModule_equivalence
      (hB.homSemisimple a) (hB.separableMonadsSplit a)

/-- The linear biequivalence with finite semisimple module categories over
a multifusion category. The equality on underlying natural transformations
records the componentwise linearity of the comparison on 2-cells. -/
theorem exists_multifusion_equivalence_semisimpleModuleCat (k : Type w) [Field k]
    [IsAlgClosed k] [CharZero k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    (hB : IsFiniteSemisimpleTwoCategory B k) :
    ∃ (A : Type (max v w')) (_ : Category.{w'} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A)
      (_ : AdmitsMultifusion k A) (F : B ⥤ᵖ SemisimpleModuleCat.{w', max v w'} k A),
      (∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) (c : k),
        (F.map₂ (η + c • θ)).hom.hom = (F.map₂ η).hom.hom + c • (F.map₂ θ).hom.hom) ∧
      F.IsLinear k ∧ IsBiequivalence F := by
  let := hB.toLocallyFiniteSemisimple
  let := LocallyFiniteSemisimple.bicategoryLocallyLinear (B := B) k
  obtain ⟨a, ha⟩ := hB.exists_forall_retract
  let := EndCat.monoidalPreadditive (a := a) k
  let := EndCat.monoidalLinear (a := a) k
  let := EndCat.isMultifusion (hB.homSemisimple a a) hB.adjoints.both
  let F := homModulePseudofunctor k (hB.homSemisimple a)
  have hF := homModulePseudofunctor_isLinear k (hB.homSemisimple a)
  refine ⟨EndCat a, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F, ?_, hF,
    homModulePseudofunctor_isBiequivalence_of_condensations hB a ha⟩
  · intro b c f g η θ r
    let := hF.additive b c
    let := hF.linear b c
    have e : (F.mapFunctor b c).map (η + r • θ) =
        (F.mapFunctor b c).map η + r • (F.mapFunctor b c).map θ := by
      rw [Functor.map_add, Functor.map_smul]
    exact congrArg RightModuleFunctor.natTrans e

end CategoryTheory.Bicategory
