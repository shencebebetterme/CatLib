/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Base changes and dense embeddings of multifusion 2-categories are multifusion.
-/
public import CatLib.TwoCategory.Classification.BaseChange.Adjoints
public import CatLib.TwoCategory.Classification.BaseChange.Dense
public import CatLib.TwoCategory.Classification.BaseChange.DualPair
public import CatLib.TwoCategory.Classification.BaseChange.Recognition
public import CatLib.TwoCategory.Classification.BaseChange.RetractDuals
public import CatLib.TwoCategory.Classification.BaseChange.Semisimple

@[expose] public section
open CatLib
/-!
# Base changes of multifusion 2-categories are multifusion

Let the values of a strict functor from a multifusion 2-category have all objects of its target as
retracts.  If idempotents and separable monads on the values split in the target, it is multifusion
as soon as the 1-morphisms between the values are finite semisimple and have adjoints.

* `CatLib.HigherCategory.MultifusionClassification.isMultifusion_of_retracts`: the criterion.
* `CatLib.HigherCategory.MultifusionClassification.IsBaseChange.isMultifusion`: base changes to super
  vector spaces.
* `CatLib.HigherCategory.MultifusionClassification.IsDenseEmbedding.isMultifusion`: dense embeddings.
-/

universe w w' v u v₁ v₂ u₁ u₂

open CategoryTheory Bicategory CatLib.TwoCategory CatLib.TensorCategory Limits

namespace CatLib.HigherCategory.MultifusionClassification

/-- A linear Gray monoid in which idempotents split is multifusion if all objects are retracts of
one object that has duals, on which separable monads split, and whose 1-endomorphisms have adjoints
and form a finite semisimple category. -/
theorem isMultifusion_of_retracts {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D : LinearGrayCat.{u, u} k (Fin 1)} (a : D.hom 0 0) (h₁ : Linear.IsFiniteSemisimple k (a ⟶ a))
    (h₂ : ∀ f : a ⟶ a, HasBothAdjoints f) (h₃ : ∀ b c : D.hom 0 0, IsIdempotentComplete (b ⟶ c))
    (h₄ : SeparableMonadsSplitAt a)
    (h₅ : ∀ b : D.hom 0 0, Nonempty (Condensation a b))
    (h₆ : ∃ z, D.IsDualPair a z) (h₇ : ∃ z, D.IsDualPair z a) : D.IsMultifusion := by
  have h := isFiniteSemisimpleTwoCategory_of_retracts (B := (D.hom 0 0).Obj) a h₁ h₂ h₃ h₄ h₅
  exact ⟨h, hasDuals_of_retracts h fun y => ⟨a, h₅ y, h₆, h₇⟩⟩

/-- **A linear Gray monoid with a dense embedding of a multifusion 2-category is multifusion** if
idempotents split and separable monads on values split. -/
theorem IsDenseEmbedding.isMultifusion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D D' : LinearGrayCat.{u, u} k (Fin 1)} {Φ : LinearGrayCat.Functor D D'}
    (hΦ : IsDenseEmbedding Φ) (hD : D.IsMultifusion)
    (h₁ : ∀ y y' : D'.hom 0 0, IsIdempotentComplete (y ⟶ y'))
    (h₂ : ∀ (x : D.hom 0 0), SeparableMonadsSplitAt (Φ.obj 0 0 x : D'.hom 0 0)) : D'.IsMultifusion := by
  obtain ⟨a, ha⟩ := hD.isFiniteSemisimpleTwoCategory.exists_forall_retract
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := hD.hasDuals a
  refine isMultifusion_of_retracts (Φ.obj 0 0 a) ?_ (fun f => ?_) h₁ (h₂ a) (fun y => ?_)
    ⟨_, isDualPair_map Φ hz⟩ ⟨_, isDualPair_map Φ hz'⟩
  · have := (hΦ.isWeakEquivalence fun i j x y => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1.toIsIdempotentComplete
      ).isEquivalence 0 0 a a
    have := ((Φ.fn 0 0).linear a a).1
    have := ((Φ.fn 0 0).linear a a).2
    exact Linear.IsFiniteSemisimple.of_equivalence ((Φ.fn 0 0).map a a)
      (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a a)
  · obtain ⟨g, ⟨r⟩⟩ := hΦ.exists_retract f
    have h := hD.isFiniteSemisimpleTwoCategory.adjoints.both g
    have := h₁ (Φ.obj 0 0 a) (Φ.obj 0 0 a)
    exact (h.map (Φ.fn 0 0).toPseudofunctor).of_retract r
  · obtain ⟨x, ⟨c⟩⟩ := hΦ.exists_retract_id y
    exact ⟨((ha x).some.map (Φ.fn 0 0).toPseudofunctor).comp c⟩

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {t : SuperFiberFunctor k E}
  {X : CentralCat.{u, u} k (Fin 1) E} {Y : CentralCat.{u, u} k (Fin 1) (VecG.superVec k)}

/-- **A base change of a multifusion 2-category to super vector spaces is multifusion** if
idempotents split, separable monads on values split, and every object is a retract of a value. -/
theorem IsBaseChange.isMultifusion [IsAlgClosed k] [CharZero k] [AdmitsMultifusion k E]
    (hX : X.toGrayCat.IsMultifusion)
    {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ)
    (h₁ : ∀ y y' : Y.toGrayCat.hom 0 0, IsIdempotentComplete (y ⟶ y'))
    (h₂ : ∀ (x : X.toGrayCat.hom 0 0),
      SeparableMonadsSplitAt (Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0))
    (h₃ : ∀ y : Y.toGrayCat.hom 0 0, ∃ x : X.toGrayCat.hom 0 0,
      Nonempty (Condensation (Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) y)) :
    Y.toGrayCat.IsMultifusion := by
  obtain ⟨a, ha⟩ := hX.isFiniteSemisimpleTwoCategory.exists_forall_retract
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := hX.hasDuals a
  refine isMultifusion_of_retracts (Φ.functor.obj 0 0 a)
    (hΦ.isFiniteSemisimple t hX a a (hΦ.hasFiniteBiproducts t hX a a (h₁ _ _)) (h₁ _ _))
    (fun f => hΦ.hasAdjoints t hX h₁ f) h₁ (h₂ a) (fun y => ?_)
    ⟨_, isDualPair_map Φ.functor hz⟩ ⟨_, isDualPair_map Φ.functor hz'⟩
  obtain ⟨x, ⟨c⟩⟩ := h₃ y
  exact ⟨((ha x).some.map (Φ.functor.fn 0 0).toPseudofunctor).comp c⟩

end CatLib.HigherCategory.MultifusionClassification
