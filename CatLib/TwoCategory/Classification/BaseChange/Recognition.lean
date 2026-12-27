/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Condensation.Hom
public import CatLib.TensorCategory.Recognition
/-
A criterion for linear 2-categories to be finite semisimple.
-/
public import CatLib.CategoryTheory.Bicategory.HomModule.Linear
public import CatLib.TwoCategory.Classification.BaseChange.Sums
public import CatLib.CategoryTheory.Semisimple.NaturalRetract
public import CatLib.TwoCategory.FiniteSemisimpleTransfer
public import CatLib.TwoCategory.Suspension.ModFiniteSemisimple

@[expose] public section
open CatLib
/-!
# Recognition of finite semisimple 2-categories

Let every object of a linear 2-category be a retract of one object `a`, let the category of
1-endomorphisms of `a` be finite semisimple with adjoints, and let idempotent 2-morphisms and the
separable monads on `a` split.  Then the 2-category is that of the finite semisimple module
categories of the multifusion category of 1-endomorphisms, so it is finite semisimple.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.isFiniteSemisimpleTwoCategory_of_retracts`: the
  criterion.
-/

universe w w' v u

open CategoryTheory Bicategory Limits CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B] {a b : B}

omit [LocallyFiniteLinear k B] in
/-- Finite semisimplicity of hom categories descends along condensations
at both endpoints whenever idempotents split in the target. -/
theorem isFiniteSemisimple_hom_of_retracts [LocallyLinear k B] {a a' b b' : B}
    (h : Linear.IsFiniteSemisimple k (a ⟶ a')) [IsIdempotentComplete (b ⟶ b')]
    (c : Condensation a b) (d : Condensation a' b') :
    Linear.IsFiniteSemisimple k (b ⟶ b') :=
  h.of_naturalRetract (precomp b' c.f ⋙ postcomp a d.g) (postcomp a d.f ⋙ precomp b' c.g)
    (c.homRetract d)

/-- The 1-endomorphisms of an object form a multifusion category if they are finite semisimple and
have adjoints. -/
theorem isMultifusion_endCat (h : Linear.IsFiniteSemisimple k (a ⟶ a))
    (h' : ∀ f : a ⟶ a, HasBothAdjoints f) : CatLib.AdmitsMultifusion k (EndCat a) :=
  have h₁ := HomCat.isFiniteAbelian h
  have h₂ := HomCat.isSemisimple h
  have h₃ : AdmitsLocallyFinite k (EndCat a) := inferInstance
  (h₃.multitensor (EndCat.nonempty_rigidCategory h') (EndCat.monoidalPreadditive k)
    (EndCat.monoidalLinear k)).multifusion
    (AdmitsFiniteAbelian.finite_simples (k := k) (C := HomCat a a)) h₂

variable [IsAlgClosed k] [CharZero k]

/-- **A criterion for finite semisimple 2-categories.**  A linear 2-category in which idempotent
2-morphisms split is finite semisimple if every object is a retract of an object `a` whose category
of 1-endomorphisms is finite semisimple with adjoints and on which separable monads split. -/
theorem isFiniteSemisimpleTwoCategory_of_retracts (a : B)
    (h₁ : Linear.IsFiniteSemisimple k (a ⟶ a)) (h₂ : ∀ f : a ⟶ a, HasBothAdjoints f)
    (h₃ : ∀ b c : B, IsIdempotentComplete (b ⟶ c))
    (h₄ : SeparableMonadsSplitAt a)
    (h₅ : ∀ b : B, Nonempty (Condensation a b)) :
    IsFiniteSemisimpleTwoCategory B k := by
  have h (b : B) : Linear.IsFiniteSemisimple k (a ⟶ b) :=
    isFiniteSemisimple_hom_of_retracts h₁ (.refl a) (h₅ b).some
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have := isMultifusion_endCat h₁ h₂
  have := SemisimpleModuleCat.locallyLinear.{w', max v w'} (k := k) (A := EndCat a)
  have hF := homModulePseudofunctor_isLinear k h
  have := hF.additive
  have := hF.linear
  exact CatLib.HigherCategory.MultifusionClassification.isFiniteSemisimpleTwoCategory_of_equivalence
    (homModulePseudofunctor k h)
    (fun b c =>
      let t := (h₅ b).some.retraction
      homModulePseudofunctor_mapFunctor_isEquivalence k h t.i t.r t.retract (h₃ b c))
    (IsFiniteSemisimpleTwoCategory.exists_homModule_equivalence h h₄)
    (SemisimpleModuleCat.isFiniteSemisimpleTwoCategory k (EndCat a))

end CatLib.HigherCategory.MultifusionClassification
