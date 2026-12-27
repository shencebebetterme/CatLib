/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Sums.Functor
public import CatLib.TwoCategory.SimpleObjectMap
public import CatLib.TwoCategory.ObjectEquivalence
public import CatLib.CategoryTheory.Bicategory.AdjunctionTransport
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.TwoCategory.Gray.End
/-
Finite semisimplicity along equivalences of linear 2-categories.
-/
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ZeroObject
public import CatLib.TwoCategory.Reduction.RetractAdjoint
public import CatLib.CategoryTheory.Semisimple.LinearSubcategory
public import CatLib.TwoCategory.Suspension.CompletionEssSurj

@[expose] public section
/-!
# Finite semisimplicity along equivalences

A linear pseudofunctor which is essentially surjective on objects and an equivalence on each
category of 1-morphisms reflects finite semisimplicity of 2-categories.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.isFiniteSemisimpleTwoCategory_of_equivalence`: the transfer.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits CatLib.TwoCategory
open scoped Pseudofunctor.StrongTrans

namespace CatLib.HigherCategory.MultifusionClassification

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

variable (F : B ⥤ᵖ C) (he : ∀ a b, (F.mapFunctor a b).IsEquivalence)

variable (hs : ∀ c : C, ∃ a : B, Nonempty (Bicategory.Equivalence (F.obj a) c))

include he hs in
/-- Separable monads split when those of the target do. -/
theorem separableMonadsSplit_of_equivalence (hC : SeparableMonadsSplit C) :
    SeparableMonadsSplit B := by
  intro a p m hp
  let E := CatLib.TwoCategory.Gray.onEnd F a
  let _ : MonObj (F.map p) := E.monObjObj p
  obtain ⟨⟨x, l, r, S, hS⟩⟩ := hC (F.obj a) (F.map p) (hp.map E p)
  have h₀ : SplitsThrough (F.map p) (mapMul F (monadMul p)) x :=
    ⟨l, r, S.adj, ⟨hS.section_, hS.id⟩, S.ψ, S.mul⟩
  obtain ⟨G, -, ⟨θ⟩⟩ := (show IsBiequivalence F from ⟨he, hs⟩).exists_quasiInverse
  have h₁ := h₀.map G
  rw [← mapMul_comp] at h₁
  have h₂ := SplitsThrough.of_trans (F := Pseudofunctor.id B) θ.hom
    (θ.appEquivalence a).isEquivalence h₁
  have h₃ : SplitsThrough p (monadMul p) (G.obj x) := by
    have : mapMul (Pseudofunctor.id B) (monadMul p) = monadMul p := Category.id_comp _
    rwa [this] at h₂
  exact h₃.separableSplitting p

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyFiniteLinear k C]
  [∀ a b, (F.mapFunctor a b).Additive]

variable [∀ a b, (F.mapFunctor a b).Linear k]

omit [LocallyFiniteLinear k B] [LocallyFiniteLinear k C] in
include he in
/-- The categories of 1-morphisms are finite semisimple when those of the target are. -/
theorem isFiniteSemisimple_hom_of_equivalence
    (hC : ∀ x y : C, Linear.IsFiniteSemisimple k (x ⟶ y)) (a b : B) :
    Linear.IsFiniteSemisimple k (a ⟶ b) := by
  have := he a b
  exact Linear.IsFiniteSemisimple.of_equivalence_target (F.mapFunctor a b) (hC _ _)

include he hs in
omit [LocallyFiniteLinear k C] in
/-- **Finite semisimplicity is reflected by equivalences.**  A linear pseudofunctor into a finite
semisimple 2-category that is essentially surjective on objects and an equivalence on the
categories of 1-morphisms has a finite semisimple source. -/
theorem isFiniteSemisimpleTwoCategory_of_equivalence (hC : IsFiniteSemisimpleTwoCategory C k) :
    IsFiniteSemisimpleTwoCategory B k where
  homSemisimple := isFiniteSemisimple_hom_of_equivalence F he hC.homSemisimple
  adjoints := .of_forall fun f => HasBothAdjoints.of_map F he (hC.adjoints.both (F.map f))
  hasFiniteSums :=
    haveI (a b : B) :=
      (isFiniteSemisimple_hom_of_equivalence F he hC.homSemisimple a b).1.toHasFiniteBiproducts
    (show IsBiequivalence F from ⟨he, hs⟩).hasFiniteSums hC.hasFiniteSums
  separableMonadsSplit := separableMonadsSplit_of_equivalence F he hs hC.separableMonadsSplit
  finite_equivalenceClasses :=
    have := hC.finite_equivalenceClasses
    Finite.of_injective _ (SimpleObjectClass.embedding F he).injective

end CatLib.HigherCategory.MultifusionClassification
