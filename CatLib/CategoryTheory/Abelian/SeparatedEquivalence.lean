/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:33:39 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SeparatedImages
public import CatLib.CategoryTheory.Abelian.Product
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Recovering a category from two disjoint Serre classes

The binary sum functor is fully faithful because both off-diagonal entries
of every morphism vanish. A decomposition of each object then suffices for
essential surjectivity. No finiteness or module action is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleDirectSum

open CategoryTheory Limits
open scoped CatLib.AbelianProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M]

/-- Send a pair of objects in two full subcategories to their biproduct. -/
def sumFunctor (S T : ObjectProperty M) : S.FullSubcategory × T.FullSubcategory ⥤ M where
  obj p := p.1.obj ⊞ p.2.obj
  map f := biprod.map f.1.hom f.2.hom
  map_id p := by
    change biprod.map (𝟙 p.1.obj) (𝟙 p.2.obj) = _
    apply biprod.hom_ext <;> simp
  map_comp f g := by
    change biprod.map (f.1.hom ≫ g.1.hom) (f.2.hom ≫ g.2.hom) = _
    apply biprod.hom_ext <;> simp

instance sumFunctor_additive (S T : ObjectProperty M) : (sumFunctor S T).Additive where
  map_add := by
    intro p q f g
    change biprod.map (f.1.hom + g.1.hom) (f.2.hom + g.2.hom) =
      biprod.map f.1.hom f.2.hom + biprod.map g.1.hom g.2.hom
    apply biprod.hom_ext <;> simp [Preadditive.add_comp, Preadditive.comp_add]

instance sumFunctor_linear (k : Type*) [Field k] [Linear k M] (S T : ObjectProperty M) :
    (sumFunctor S T).Linear k where
  map_smul f r := by
    change biprod.map (r • f.1.hom) (r • f.2.hom) = r • biprod.map f.1.hom f.2.hom
    apply biprod.hom_ext <;> simp [Linear.smul_comp, Linear.comp_smul]

instance sumFunctor_faithful (S T : ObjectProperty M) : (sumFunctor S T).Faithful where
  map_injective := by
    intro p q f g h
    change biprod.map f.1.hom f.2.hom = biprod.map g.1.hom g.2.hom at h
    apply Prod.hom_ext
    · apply S.hom_ext
      simpa using congrArg (fun u => biprod.inl ≫ u ≫ biprod.fst) h
    · apply T.hom_ext
      simpa using congrArg (fun u => biprod.inr ≫ u ≫ biprod.snd) h

variable {S T : ObjectProperty M} [S.IsSerreClass] [T.IsSerreClass]
    (disj : ∀ X, S X → T X → IsZero X)

include disj in
/-- A morphism between two sums is determined by its two diagonal entries. -/
theorem sumFunctor_full : (sumFunctor S T).Full := by
  constructor
  intro p q f
  change p.1.obj ⊞ p.2.obj ⟶ q.1.obj ⊞ q.2.obj at f
  have h₁ := hom_eq_zero_of_disjoint_classes disj p.1.property q.2.property
    (biprod.inl ≫ f ≫ biprod.snd)
  have h₂ := hom_eq_zero_of_disjoint_classes (S := T) (T := S) (fun X t s => disj X s t)
    p.2.property q.1.property (biprod.inr ≫ f ≫ biprod.fst)
  refine ⟨⟨S.homMk (biprod.inl ≫ f ≫ biprod.fst), T.homMk (biprod.inr ≫ f ≫ biprod.snd)⟩, ?_⟩
  change biprod.map (biprod.inl ≫ f ≫ biprod.fst) (biprod.inr ≫ f ≫ biprod.snd) = f
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [h₁, h₂]

include disj in
/-- An internal decomposition into disjoint Serre classes gives an equivalence
from their product, with the canonical direct sum as its forward functor. -/
theorem sumFunctor_isEquivalence
    (split : ∀ X, ∃ A B, S A ∧ T B ∧ Nonempty (X ≅ A ⊞ B)) :
    (sumFunctor S T).IsEquivalence := by
  have : (sumFunctor S T).Full := sumFunctor_full disj
  have : (sumFunctor S T).EssSurj := by
    constructor
    intro X
    obtain ⟨A, B, a, b, ⟨e⟩⟩ := split X
    exact ⟨(⟨A, a⟩, ⟨B, b⟩), ⟨e.symm⟩⟩
  exact {}

end CatLib.ModuleDirectSum
