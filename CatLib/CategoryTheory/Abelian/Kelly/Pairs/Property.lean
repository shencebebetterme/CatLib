/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:38:08 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Lift
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Transformations


/-! # The universal property for the category of pairs

The proof factors restriction through the linear tensor product. In
the first step the only relations on the generators are bilinearity.
In the second step one freely adds finite colimits and imposes the
cokernel relations from both factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (C D : Type u) [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasFiniteColimits C] [HasFiniteColimits D]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

variable {k C D}

/-- Extension across both steps is unique on natural transformations. -/
theorem existsUnique (F G : Rex k (Product k C D) E)
    (α : (precompose (pairs k C D) E).obj F ⟶ (precompose (pairs k C D) E).obj G) :
    ∃! β : F ⟶ G, (precompose (pairs k C D) E).map β = α := by
  have := additive F.obj F.property.1
  have := additive G.obj G.property.1
  have : PreservesFiniteColimits F.obj := F.property.1
  have : PreservesFiniteColimits G.obj := G.property.1
  have : F.obj.Linear k := F.property.2
  have : G.obj.Linear k := G.property.2
  obtain ⟨γ,hγ,uγ⟩ := LinearTensorProduct.existsUnique_natTrans k
    (F := gen k (relations k C D) ⋙ F.obj) (G := gen k (relations k C D) ⋙ G.obj) α.hom
  obtain ⟨β,hβ,uβ⟩ := Sketch.existsUnique_natTrans F.obj G.obj γ
  refine ⟨ObjectProperty.homMk β,ObjectProperty.hom_ext _ ?_,fun t ht => ?_⟩
  · exact (congrArg (Functor.whiskerLeft (exterior k C D)) hβ).trans hγ
  · exact ObjectProperty.hom_ext _ (uβ t.hom (uγ _ (congrArg InducedCategory.Hom.hom ht)))

variable (k C D E)

/-- Theorem 7 for the finite closure inside the category of models.
The target can be in any object universe. -/
theorem universal : (precompose (pairs k C D) E).IsEquivalence where
  faithful := ⟨fun {F G} {_ _} h => (existsUnique F G _).unique h rfl⟩
  full := ⟨fun {F G} α => (existsUnique F G α).exists⟩
  essSurj := ⟨fun T => ⟨extension T,⟨restriction T⟩⟩⟩

end CatLib.Kelly.Pairs
