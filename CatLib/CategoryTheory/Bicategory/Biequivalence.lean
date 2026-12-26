/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.CatEnriched
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.Data.List.FinRange

@[expose] public section
universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudonatural transformation `φ : F ⇒ G` is a *pseudonatural equivalence* if each component
1-cell `φ_a : Fa ⟶ Ga` is an equivalence in `C`.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, §10.4.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Proposition 6.2.16.
Catalogue: ht-def-pseudonatural-equivalence. -/
def StrongTrans.IsPseudonaturalEquivalence {F G : B ⥤ᵖ C} (φ : StrongTrans F G) : Prop :=
  ∀ a : B, ∃ e : Bicategory.Equivalence (F.obj a) (G.obj a), e.hom = φ.app a

/-- A pseudofunctor `F : B ⥤ᵖ C` is a *biequivalence* if it is surjective on objects up to
equivalence (every `c : C` is equivalent to some `F b`) and a local equivalence (each functor
`F_{a,b} : (a ⟶ b) ⥤ (Fa ⟶ Fb)` of hom-categories is an equivalence of categories).

Original citation: Riehl, Verity, Elements of ∞-Category Theory, §10.4.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Theorem 7.4.1;
Flake–Laugwitz–Posur, Projection formulas and induced functors on centers of monoidal categories,
arXiv:2402.10094.
Catalogue: ht-def-biequivalence-of-bicategories. -/
def IsBiequivalence (F : B ⥤ᵖ C) : Prop :=
  (∀ c : C, ∃ b : B, Nonempty (Bicategory.Equivalence (F.obj b) c)) ∧
    ∀ a b : B, (F.mapFunctor a b).IsEquivalence

variable (F : B ⥤ᵖ C)

end CategoryTheory.Pseudofunctor
