/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PivotalPair
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Frobenius reciprocity on double-dual intertwiners -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

instance doubleDual_additive : (doubleDual C).Additive where
  map_add := by
    intro X Y f g
    have add {A B : C} (f g : A ⟶ B) : (f + g)ᘁ = fᘁ + gᘁ := by
      simp [rightAdjointMate, Preadditive.add_comp, Preadditive.comp_add]
    exact (congrArg rightAdjointMate (add f g)).trans (add _ _)

instance doubleDual_linear : (doubleDual C).Linear k where
  map_smul f r := by simp [doubleDual, rightAdjointMate]

namespace PivotalPair

/-- The space of linear maps intertwining two double-dual comparisons. -/
def homSpace (X Y : PivotalPair C) : Submodule k (X.obj ⟶ Y.obj) where
  carrier := {f | f ≫ Y.lift.hom = X.lift.hom ≫ (doubleDual C).map f}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change (f + g) ≫ _ = _ ≫ _
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  smul_mem' r f hf := by
    change (r • f) ≫ _ = _ ≫ _
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hf]

/-- Bending a strand gives the usual linear adjunction restricted to intertwiners. -/
def homReciprocity (X Y Z : PivotalPair C) :
    homSpace k (dual Y ⊗ X) Z ≃ₗ[k] homSpace k X (Y ⊗ Z) where
  toFun f := tensorLeftHomEquiv X Y (dual Y) Z f
  invFun f := (tensorLeftHomEquiv X Y (dual Y) Z).symm f
  left_inv f := (tensorLeftHomEquiv X Y (dual Y) Z).left_inv f
  right_inv f := (tensorLeftHomEquiv X Y (dual Y) Z).right_inv f
  map_add' f g := Subtype.ext (map_add (tensorLeftHomLinearEquiv k X.obj Y.obj (Y.objᘁ) Z.obj) f.1 g.1)
  map_smul' r f := Subtype.ext (map_smul (tensorLeftHomLinearEquiv k X.obj Y.obj (Y.objᘁ) Z.obj) r f.1)

end PivotalPair
end CatLib.FusionCenter
