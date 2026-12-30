/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Linear.Bilinear
public import CatLib.CategoryTheory.Linear.TensorProduct
public import CatLib.CategoryTheory.Linear.Tmul

/-! # Linear extension of bilinear functors

Over a commutative ring, bilinearity on arrows is equivalent to factoring
through the tensor product of each pair of Hom modules. The extension uses
the linear tensor product of categories, with arbitrary object and Hom universes.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace CatLib.LinearTensorProduct

variable {k : Type*} [CommRing k] {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Preadditive C] [Preadditive D] [Preadditive P] [Linear k C] [Linear k D] [Linear k P]
    {E : C × D ⥤ P}

namespace IsBilinear

variable (h : IsBilinear E k)

/-- The extension to the linear tensor product, with linearity of the partial
functors inferred from the equations on pairs of arrows. -/
abbrev lift : LinearTensorProduct k C D ⥤ P :=
  @LinearTensorProduct.lift k C D _ _ _ _ _ _ _ P _ _ _ E
    h.additive_left h.linear_left h.additive_right h.linear_right

/-- Restricting the linear extension to pure pairs recovers the bifunctor. -/
def exteriorIso : exterior k C D ⋙ h.lift ≅ E :=
  @LinearTensorProduct.exteriorLiftIso k C D _ _ _ _ _ _ _ P _ _ _ E
    h.additive_left h.linear_left h.additive_right h.linear_right

/-- Computation of the extension on a pure tensor. -/
theorem lift_tmul {X Y : LinearTensorProduct k C D} (f : X.left ⟶ Y.left)
    (g : X.right ⟶ Y.right) :
    h.lift.map (X := X) (Y := Y) (f ⊗ₜ[k] g) = E.map (Prod.mkHom f g) :=
  @LinearTensorProduct.liftHom_tmul k C D _ _ _ _ _ _ _ P _ _ _ E
    h.additive_left h.linear_left h.additive_right h.linear_right X Y f g

/-- The tensor criterion for bilinearity. -/
theorem iff_tmul : IsBilinear E k ↔
    ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
      (E.obj (X, Y) ⟶ E.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = E.map (Prod.mkHom f g) := by
  constructor
  · exact fun h X X' Y Y' =>
      ⟨h.lift.mapLinearMap k (X := ⟨X,Y⟩) (Y := ⟨X',Y'⟩),
        fun f g => h.lift_tmul (X := ⟨X,Y⟩) (Y := ⟨X',Y'⟩) f g⟩
  · intro H
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro X X' Y Y' <;> obtain ⟨e, he⟩ := H X X' Y Y' <;> intros
    · exact TensorCategory.map_add_left_of_tmul e he _ _ _
    · exact TensorCategory.map_add_right_of_tmul e he _ _ _
    · exact TensorCategory.map_smul_left_of_tmul e he _ _ _
    · exact TensorCategory.map_smul_right_of_tmul e he _ _ _

/-- A Hom isomorphism carrying simple tensors to pairs implies bilinearity. -/
theorem of_homEquiv (h : ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
    (E.obj (X, Y) ⟶ E.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = E.map (Prod.mkHom f g)) :
    IsBilinear E k :=
  iff_tmul.mpr fun X X' Y Y' => (h X X' Y Y').imp' LinearEquiv.toLinearMap fun _ he => he

end IsBilinear

end CatLib.LinearTensorProduct
