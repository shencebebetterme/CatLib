/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:03:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.TensorFunctorReconstruction
public import CatLib.TensorCategory.Module.AdjointLineator
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.FusionCategory.ReverseTensor

/-! # Projection formulas for a left adjoint to a tensor functor

For `G ⊣ F` and strong monoidal `F : C → D`, the comparison maps
`G(F(X) ⊗ P) → X ⊗ G(P)` and `G(P ⊗ F(X)) → G(P) ⊗ X` are isomorphisms
when `X` has the corresponding dual. Only the source of `F` needs duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (a : G ⊣ F)

/-- The tensorator `F(X) ⊗ F(Y) → F(X ⊗ Y)` makes `F` a lax module
functor from the regular action to its restriction along `F`. -/
@[instance_reducible] def tensoratorLineator (F : C ⥤ D) [F.Monoidal] :
    letI := leftAction F; F.LaxLeftLinear C := by
  letI := leftAction F
  exact {
    μₗ := μ F
    μₗ_naturality_left := fun f Y => μ_natural_left F f Y
    μₗ_naturality_right := fun X {_ _} f => μ_natural_right F X f
    μₗ_associativity := fun X Y Z => by
      change μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom =
        (δ F X Y ▷ F.obj Z ≫ (α_ _ _ _).hom) ≫ _ ◁ μ F Y Z ≫ μ F X (Y ⊗ Z)
      rw [Category.assoc, ← Functor.LaxMonoidal.associativity F]
      simp only [← comp_whiskerRight_assoc, δ_μ, id_whiskerRight, Category.id_comp]
    μₗ_unitality := fun Y => by
      change η F ▷ F.obj Y ≫ (λ_ _).hom = μ F _ Y ≫ F.map (λ_ Y).hom
      rw [Functor.LaxMonoidal.left_unitality F]
      simp only [← comp_whiskerRight_assoc, η_ε, id_whiskerRight, Category.id_comp] }

/-- The mate of `F(X) ◁ η_P` followed by the tensorator is the left
projection isomorphism `G(F(X) ⊗ P) ≅ X ⊗ G(P)`. -/
def leftProjection [LeftRigidCategory C] (X : C) (P : D) :
    G.obj (F.obj X ⊗ P) ≅ X ⊗ G.obj P := by
  letI := leftAction F
  letI := tensoratorLineator F
  letI := ModuleAdjunction.leftAdjointOplax (C := C) a
  exact ModuleColineator.iso G (ᘁX) X P

@[reassoc] theorem unit_leftProjection [LeftRigidCategory C] (X : C) (P : D) :
    a.unit.app (F.obj X ⊗ P) ≫ F.map (leftProjection a X P).hom =
      F.obj X ◁ a.unit.app P ≫ μ F X (G.obj P) := by
  let := leftAction F
  let := tensoratorLineator F
  exact ModuleAdjunction.unit_colineator a X P

/-- Reversing both tensor orders preserves an adjunction, with unit
`η'_P = (η_P)^rev` and counit `ε'_X = (ε_X)^rev`. -/
def reversedAdjunction : reversedFunctor G ⊣ reversedFunctor F where
  unit := { app P := (a.unit.app P.unmop).mop
            naturality := fun _ _ f => congrArg Quiver.Hom.mop (a.unit.naturality f.unmop) }
  counit := { app X := (a.counit.app X.unmop).mop
              naturality := fun _ _ f => congrArg Quiver.Hom.mop (a.counit.naturality f.unmop) }
  left_triangle_components P := congrArg Quiver.Hom.mop (a.left_triangle_components P.unmop)
  right_triangle_components X := congrArg Quiver.Hom.mop (a.right_triangle_components X.unmop)

/-- The mate on the right gives `G(P ⊗ F(X)) ≅ G(P) ⊗ X`. -/
def rightProjection [RightRigidCategory C] (P : D) (X : C) :
    G.obj (P ⊗ F.obj X) ≅ G.obj P ⊗ X :=
  (leftProjection (reversedAdjunction a) (mop X) (mop P)).unmop

@[reassoc] theorem unit_rightProjection [RightRigidCategory C] (P : D) (X : C) :
    a.unit.app (P ⊗ F.obj X) ≫ F.map (rightProjection a P X).hom =
      a.unit.app P ▷ F.obj X ≫ μ F (G.obj P) X :=
  congrArg Quiver.Hom.unmop (unit_leftProjection (reversedAdjunction a) (mop X) (mop P))

end CatLib.TensorFunctor
