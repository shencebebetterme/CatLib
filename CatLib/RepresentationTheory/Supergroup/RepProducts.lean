/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:17:34 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.Points
public import CatLib.RepresentationTheory.Supergroup.CoefficientTensor

/-! # Diagonal action on tensor products of representations -/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup.Rep
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    {G : CommMon C ⥤ GrpCat.{v}}

/-- Diagonal action via the relative tensor product over each algebra. -/
def tensorObj (X Y : Rep G) : Rep G where
  V := X.V ⊗ Y.V
  act A g := product (X.act A g) (Y.act A g)
  one A := by rw [X.one, Y.one, product, id_tensorHom_id, Category.id_comp, δ_μ]
  mul A g h := by
    rw [X.mul, Y.mul, product, product, product, Category.assoc, Category.assoc,
      μ_δ_assoc, tensorHom_comp_tensorHom_assoc]
  natural u g := by rw [change_product, X.natural, Y.natural]

/-- The trivial representation on the tensor unit. -/
def trivial (G : CommMon C ⥤ GrpCat.{v}) : Rep G where
  V := 𝟙_ C
  act _ _ := 𝟙 _
  one _ := rfl
  mul _ _ _ := (Category.id_comp _).symm
  natural u _ := change_id u _

/-- The tensor product of equivariant maps is equivariant. -/
def tensorMap {X X' Y Y' : Rep G} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' where
  hom := f.hom ⊗ₘ g.hom
  comm A h := by
    apply (cancel_epi (μ (free A) X.V Y.V)).mp
    change _ ≫ product _ _ ≫ _ = _ ≫ _ ≫ product _ _
    rw [μ_product_assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, f.comm, g.comm,
      ← tensorHom_comp_tensorHom_assoc, ← μ_product, μ_natural_assoc]

/-- The ambient associator intertwines the diagonal actions. -/
def associatorIso (X Y Z : Rep G) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoMk (α_ X.V Y.V Z.V) fun A g => by
    apply (cancel_epi (μ (free A) (X.V ⊗ Y.V) Z.V)).mp
    apply (cancel_epi (μ (free A) X.V Y.V ▷ (free A).obj Z.V)).mp
    change _ ≫ _ ≫ product (product _ _) _ ≫ _ = _ ≫ _ ≫ _ ≫ product _ (product _ _)
    rw [μ_product_assoc, whiskerRight_comp_tensorHom_assoc, μ_product,
      ← tensorHom_comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity,
      associator_naturality_assoc, Functor.LaxMonoidal.associativity_assoc, μ_product,
      whiskerLeft_comp_tensorHom_assoc, μ_product, ← tensorHom_comp_whiskerLeft_assoc]

/-- Left unit constraint. -/
def leftUnitorIso (X : Rep G) : tensorObj (trivial G) X ≅ X :=
  isoMk (λ_ X.V) fun A g => by
    apply (cancel_epi (μ (free A) (𝟙_ C) X.V)).mp
    apply (cancel_epi (ε (free A) ▷ (free A).obj X.V)).mp
    change _ ≫ _ ≫ product (𝟙 _) _ ≫ _ = _
    rw [μ_product_assoc, id_tensorHom, ← whisker_exchange_assoc,
      ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality,
      ← Functor.LaxMonoidal.left_unitality_assoc]

/-- Right unit constraint. -/
def rightUnitorIso (X : Rep G) : tensorObj X (trivial G) ≅ X :=
  isoMk (ρ_ X.V) fun A g => by
    apply (cancel_epi (μ (free A) X.V (𝟙_ C))).mp
    apply (cancel_epi ((free A).obj X.V ◁ ε (free A))).mp
    change _ ≫ _ ≫ product _ (𝟙 _) ≫ _ = _
    rw [μ_product_assoc, tensorHom_id, whisker_exchange_assoc,
      ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality,
      ← Functor.LaxMonoidal.right_unitality_assoc]

end CatLib.Supergroup.Rep
