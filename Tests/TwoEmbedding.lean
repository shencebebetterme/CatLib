/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:26:42 +08:00
-/
import CatLib.TwoCategory.Modules.Embedding

/-! # The regular pseudofunctor and generation by condensations

Exercise the embedding on cells, on its compositor, and on the given
module action. The last examples use the general composition and
generation results.
-/

open CategoryTheory CatLib CatLib.TwoCategory
noncomputable section
universe v u w
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MultifusionCategory k C]

local notation "pt" => MonoidalSingleObj.star C

example : (ModCat.embedding k C).obj pt = ModCat.regular k C := rfl

example : ((ModCat.embedding k C).mapFunctor pt pt).IsEquivalence := inferInstance

section
open MonoidalCategory MonoidalLeftAction

example (X m : C) :
    ((ModCat.embedding k C).map (X := pt) (Y := pt) X).obj.toFunctor.obj m = m ⊗ X := rfl

example {X Y : C} (f : X ⟶ Y) (m : C) :
    ((ModCat.embedding k C).map₂ (a := pt) (b := pt) (f := X) (g := Y) f).hom.hom.app m =
      m ◁ f := ModCat.embedding_map₂_app k C f m

example (X Y m : C) :
    ((ModCat.embedding k C).mapComp (a := pt) (b := pt) (c := pt) X Y).hom.hom.hom.app m =
      (α_ m X Y).inv := ModCat.embedding_mapComp_app k C m X Y

example (M : ModCat.{v,u} k C) (F : ModCat.regular k C ⟶ M) (X : C) :
    X ⊙ₗ F.obj.toFunctor.obj (𝟙_ C) ≅ F.obj.toFunctor.obj (show C from 𝟙_ C ⊗ X) :=
  (ModCat.orbitIso F).app X

end

variable [IsAlgClosed k] [CharZero k]

example : Generates ((ModCat.embedding k C).obj pt) :=
  (ModCat.condensationEmbedding k C).generates

example (M : ModCat.{v,u} k C) :
    ∃ (X : C) (c : Condensation (ModCat.regular k C) M),
      Nonempty (c.f ≫ c.g ≅ (ModCat.regularEnd k C).functor.obj X) := by
  obtain ⟨_, X, c, h⟩ := (ModCat.condensationEmbedding k C).exists_comparison M
  exact ⟨X, c, h⟩

example {D : Type*} [Bicategory D] (G : CondensationEmbedding (ModCat.{v,u} k C) D) :
    Generates (G.functor.obj (ModCat.regular k C)) :=
  ((ModCat.condensationEmbedding k C).comp G).generates

#print axioms Condensation.map
#print axioms CondensationEmbedding.ofBiequivalence
#print axioms CondensationEmbedding.comp
#print axioms CondensationEmbedding.exists_comparison
#print axioms CondensationEmbedding.generates
#print axioms deloopAt
#print axioms deloopAt_isEquivalence
#print axioms ModCat.embedding
#print axioms ModCat.embedding_isEquivalence
#print axioms ModCat.embedding_mapComp_app
#print axioms ModCat.orbitIso
#print axioms ModCat.orbitIso_naturality
#print axioms ModCat.condensationEmbedding
