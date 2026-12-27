/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:07:45 +08:00
-/
import CatLib.TwoCategory.Condensation

/-! # Clients of 2-condensations and separable splittings

The first examples are valid in a weak bicategory. The concrete examples
use ordinary algebras for monads and internal right modules.
-/

open CategoryTheory CatLib CatLib.TwoCategory

universe w v u
noncomputable section

section
open Bicategory
variable {B : Type u} [Bicategory.{w, v} B] {X Y Z : B} {e : X ⟶ X}

-- Composition gives a split 2-condensation monad without choosing units.
example (c : Condensation X Y) (d : Condensation Y Z) :
    (c.comp d).toCondensationMonad.Splitting := (c.comp d).splitting

example (c : Condensation X Y) (d : Condensation Y Z) :
    (c.comp d).toCondensationMonad.comul ≫
      ((c.comp d).f ≫ (c.comp d).g) ◁ (c.comp d).toCondensationMonad.comul =
    (c.comp d).toCondensationMonad.comul ≫
      (c.comp d).toCondensationMonad.comul ▷ ((c.comp d).f ≫ (c.comp d).g) ≫
        (α_ _ _ _).hom :=
  (c.comp d).toCondensationMonad.coassoc

-- Whiskering by the return leg stays faithful after precomposing by an equivalence.
example (p : Bicategory.Equivalence X Y) (c : Condensation Y Z)
    {f g : X ⟶ Z} (α β : f ⟶ g)
    (eq : α ▷ ((Condensation.ofEquivalence p).comp c).g =
      β ▷ ((Condensation.ofEquivalence p).comp c).g) : α = β :=
  ((Condensation.ofEquivalence p).comp c).whiskerRight_injective eq

-- A failure of separable splitting obstructs nonunital condensation completeness.
example [m : MonObj e] (sep : IsSeparableAlgebraObject e)
    (no : ¬ Nonempty (SeparableSplitting m)) : ¬ IsCondensationComplete B :=
  fun h => no ((h.separable_iff_splits e).mp sep)

-- The triangle identities come from unitality of the split monad.
example (m : SeparableMonad e) (s : m.toCondensationMonad.Splitting) :
    Bicategory.Adjunction s.condensation.f s.condensation.g :=
  (m.separableSplitting s).adj.toAdjunction

end

section
variable {C : Type (max u v)} [Category.{v} C] {T : Monad C}

example (s : MonadSeparation T) (X : C) :
    s.toSeparableMonad.toCondensationMonad.comul.toNatTrans.app X ≫
      s.toSeparableMonad.monad.mul.toNatTrans.app X = 𝟙 (T.obj X) := by
  rw [s.toSeparableMonad_comul, s.toSeparableMonad_mul, s.section_mul]

example (s : MonadSeparation T) :
    (s.toSeparableMonad.separableSplitting s.algebraSplitting).target = Cat.of T.Algebra := rfl

open MonoidalCategory MonObj
variable [MonoidalCategory C] {A : C} [MonObj A]

-- The splitting of the tensor monad of A lands in the existing module category.
example (d : A ⟶ A ⊗ A) (lin : IsBimoduleComultiplication d) (sp : d ≫ μ[A] = 𝟙 A) :
    (rightModuleSeparation d lin sp).algebraSplitting.target = Cat.of (RightModules A) := rfl

end

-- No assumption of condensation completeness, even for an arbitrary endofunctor.
example {C : Cat.{v, max u v}} (e : C ⟶ C) [m : MonObj e]
    (sep : IsSeparableAlgebraObject e) : Nonempty (SeparableSplitting m) :=
  (SeparableMonad.separable_iff_splits_in_cat e).mp sep

#print axioms coassoc_of_frobenius
#print axioms CondensationMonad.coassoc
#print axioms CondensationMonad.projector_idempotent
#print axioms Condensation.ofEquivalence
#print axioms Condensation.comp
#print axioms Condensation.toCondensationMonad
#print axioms Condensation.splitting
#print axioms Condensation.whiskerLeft_injective
#print axioms Condensation.whiskerRight_injective
#print axioms Condensation.adjunctionOfUnit
#print axioms separable_iff_exists_condensationMonad
#print axioms SeparableAdjunction.toSeparableMonad
#print axioms SeparableAdjunction.splitting
#print axioms SeparableSplitting.isSeparable
#print axioms SeparableMonad.separableSplitting
#print axioms IsCondensationComplete.separable_iff_splits
#print axioms MonadSeparation.counitSection_counit
#print axioms MonadSeparation.toSeparableMonad
#print axioms MonadSeparation.toSeparableMonad_unit
#print axioms MonadSeparation.toSeparableMonad_mul
#print axioms MonadSeparation.toSeparableMonad_comul
#print axioms MonadSeparation.algebraSplitting
#print axioms SeparableMonad.toMonadSeparation
#print axioms SeparableMonad.splittingInCat
#print axioms SeparableMonad.separable_iff_splits_in_cat
