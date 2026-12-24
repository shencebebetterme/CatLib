/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:57:27 +08:00
-/
import papers.P2014_Chen_SeparableFunctorsAndMonads.Main

/-! # Equivariant cones without the octahedral axiom, Chen Lemma 4.4(3) -/

open CategoryTheory Limits Pretriangulated CatLib
open CatLib.CategoricalGroupAction CatLib.EquivariantObject

attribute [local instance] EquivariantObject.hasShift forgetCommShift

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
  [∀ g : G, (act C g).CommShift ℤ]
  [∀ g h : G, NatTrans.CommShift (mulIso C g h).hom ℤ]
  [∀ g : G, (act C g).IsTriangulated] [IsIdempotentComplete C]
  (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => Fintype.card G • f))

include div

example : ∃! P : Pretriangulated (EquivariantObject G C),
    letI := P
    (forget G C).IsTriangulated :=
  existsUnique_pretriangulated G C div

-- Start with any arrow in the equivariant category. Construct its cone
-- there and check that forgetting it gives a distinguished triangle.
example {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    ∃ (Z : EquivariantObject G C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f.hom g.hom h.hom ∈ distTriang C := by
  let := pretriangulated G C div
  have := forget_isTriangulated G C div
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  refine ⟨Z, g, h, ?_⟩
  have ht := (forget G C).map_distinguished _ hT
  change Triangle.mk f.hom g.hom (h.hom ≫ 𝟙 _) ∈ distTriang C at ht
  erw [Category.comp_id] at ht
  exact ht

#print axioms distinguished_of_retract
#print axioms distinguished_of_coproduct
#print axioms FunctorSeparation.complete_projector
#print axioms FunctorSeparation.pretriangulatedOfRetracts
#print axioms EquivariantObject.idempotentComplete
#print axioms EquivariantObject.hasShift
#print axioms EquivariantObject.OrbitCoproduct.forget_triangle_distinguished
#print axioms EquivariantObject.pretriangulated
#print axioms EquivariantObject.existsUnique_pretriangulated
