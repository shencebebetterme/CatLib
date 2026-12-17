/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:21:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralAugmentation
public import CatLib.FusionCategory.Grading.NeutralDominance
public import CatLib.TensorCategory.Module.AugmentedImage
public import CatLib.TensorCategory.Deequivariantization.Representation
public import CatLib.TensorCategory.Center.Finite

/-! # Descending restriction of half-braidings to the de-equivariantization

Evaluating functions at the identity gives a character of H(A) in the
neutral center. Extension along the free A-module functor factors H and
retains its dominance (EGNO 8.23.11).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory
local notation "E" => γ.neutralCarriers.FullSubcategory
local notation "B" => γ.Component 1
local notation "A" => Deequivariantization.algebra γ.neutralRepresentation

/-- The character of the image of the function algebra in the neutral center
used in descent, given by evaluation at the identity. -/
def restrictionCharacter : γ.neutralRestriction.mapMon.obj A ⟶ Mon.trivial (Center B) :=
  ((Functor.mapMonCompIso (F := γ.neutralRepresentation) (G := γ.neutralRestriction)).app
    (functionAlgebra k G)).inv ≫ γ.neutralCharacter 1

/-- The functor from the de-equivariantized centralizer to the neutral center. -/
def neutralDescent : Deequivariantization.Modules γ.neutralRepresentation ⥤ Center B :=
  RightModules.augmentedExtension γ.neutralRestriction A γ.restrictionCharacter

/-- Free induction followed by descent recovers restriction of half-braidings. -/
def neutralDescentFreeIso :
    (rightModuleMonad (A).X).free ⋙ γ.neutralDescent ≅ γ.neutralRestriction :=
  RightModules.augmentedFreeIso γ.neutralRestriction A γ.restrictionCharacter

/-- The descended functor is dominant since its values on free modules already dominate. -/
theorem neutralDescent_dominant : IsDominant γ.neutralDescent := by
  intro Z
  obtain ⟨X,S,j,p,hj,hp⟩ := γ.neutralRestriction_dominant Z
  let e := γ.neutralDescentFreeIso.app X
  exact ⟨(rightModuleMonad (A).X).free.obj X,S,j ≫ e.inv,p,inferInstance,hp⟩

end CatLib.FusionGrading

