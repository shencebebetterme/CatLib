/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:12:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import CatLib.FusionCategory.Center.Linear

/-! # Linear structure on the relative center

The defining squares for relative central morphisms are linear equations
in the ambient Hom space. Forgetting the half-braiding preserves the induced
linear structure.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.RelativeCenter
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : D ⥤ C} [F.Monoidal] [Preadditive C] [MonoidalPreadditive C]

/-- The additive subgroup cut out by the intertwining equations. -/
def homSubgroup (X Y : RelativeCenter F) : AddSubgroup (X.1 ⟶ Y.1) where
  carrier := {f | ∀ U, f ▷ F.obj U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ F.obj U ◁ f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg U
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, hf U, hg U]
  neg_mem' := by
    intro f hf U
    rw [show F.obj U ◁ (-f) = -(F.obj U ◁ f) from (tensorLeft _).map_neg,
      show (-f) ▷ F.obj U = -(f ▷ F.obj U) from (tensorRight _).map_neg,
      Preadditive.neg_comp, Preadditive.comp_neg, hf U]

/-- Relative central morphisms are the elements of the intertwiner subgroup. -/
def homSubgroupEquiv (X Y : RelativeCenter F) : (X ⟶ Y) ≃ homSubgroup X Y where
  toFun f := ⟨f.f, f.comm⟩
  invFun f := ⟨f.val, f.property⟩

instance : Preadditive (RelativeCenter F) where
  homGroup X Y := (homSubgroupEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.f g.f h.f)

instance : (forget F).Additive where map_add := by intros; rfl
instance : (restrict F).Additive where map_add := by intros; rfl
instance : MonoidalPreadditive (RelativeCenter F) := monoidalPreadditive_of_faithful (forget F)

variable (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance : Linear k (RelativeCenter F) where
  homModule X Y := by
    letI : SMul k (X ⟶ Y) := ⟨fun a f => ⟨a • f.f, fun U => by simp [f.comm U]⟩⟩
    exact Function.Injective.module k ((forget F).mapAddHom (X := X) (Y := Y))
      (fun _ _ h => Hom.ext h) fun _ _ => rfl
  smul_comp _ _ _ r f g := Hom.ext (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := Hom.ext (Linear.comp_smul _ _ _ f.f r g.f)

instance : (forget F).Linear k where map_smul := by intros; rfl
instance : (restrict F).Linear k where map_smul := by intros; rfl
instance : MonoidalLinear k (RelativeCenter F) := MonoidalLinear.ofFaithful k (forget F)

end CatLib.RelativeCenter
