/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:40:42 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # Composition of right exact linear endofunctors (EGNO 2.5.4)

For the functor associated to a bimodule, `G_M(X) = M ⊗[A] X`, the tensor
`M ⊗[A] N` acts by applying `G_N` first. Thus the convention in EGNO gives
`F ⊗ G = G ⋙ F`. We reverse Mathlib's endofunctor tensor and then restrict
it to the full subcategory of right exact linear functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits

/-- Composition with the outer functor written on the left. Like Mathlib's
`endofunctorMonoidalCategory`, this is available as a local instance, so it
does not conflict with other monoidal structures on a functor category. -/
@[instance_reducible]
def compositionMonoidalCategory (C : Type*) [Category* C] : MonoidalCategory (C ⥤ C) := by
  letI := endofunctorMonoidalCategory C
  exact Monoidal.transport (MonoidalOpposite.unmopEquiv (C ⥤ C))

attribute [local instance] compositionMonoidalCategory

namespace RightExactLinearFunctor
variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]

/-- The identity is right exact and linear, as is the composite of two
right exact linear functors. -/
theorem isMonoidal : (rightExactLinear k C C).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 C)), inferInstanceAs ((𝟭 C).Linear k)⟩
  prop_tensor F G hF hG := rightExactLinear_comp k C (F := G) (G := F) hG hF

attribute [local instance] isMonoidal

/-- The monoidal category `End_re(C)` of EGNO 2.5.4. -/
instance monoidalCategory : MonoidalCategory (RightExactLinearFunctor k C C) :=
  ObjectProperty.fullMonoidalSubcategory (rightExactLinear k C C)

/-- Forgetting right exactness and linearity is a strong monoidal inclusion
into endofunctors with the composition convention of EGNO. -/
instance inclusionMonoidal : (rightExactLinear k C C).ι.Monoidal :=
  ObjectProperty.monoidalι (rightExactLinear k C C)

@[simp] theorem tensorUnit_obj : (𝟙_ (RightExactLinearFunctor k C C)).obj = 𝟭 C := rfl

variable {k C}
variable {F F' G G' : RightExactLinearFunctor k C C}

@[simp] theorem tensor_obj (F G : RightExactLinearFunctor k C C) :
    (F ⊗ G).obj = G.obj ⋙ F.obj := rfl

@[simp] theorem tensorHom_hom (α : F ⟶ F') (β : G ⟶ G') :
    (α ⊗ₘ β).hom = β.hom ◫ α.hom := rfl

@[simp] theorem whiskerLeft_hom (F : RightExactLinearFunctor k C C) (β : G ⟶ G') :
    (F ◁ β).hom = Functor.whiskerRight β.hom F.obj := rfl

@[simp] theorem whiskerRight_hom (α : F ⟶ F') (G : RightExactLinearFunctor k C C) :
    (α ▷ G).hom = Functor.whiskerLeft G.obj α.hom := rfl

variable (k C)

/-- Composition is additive on both sides: the outer functor is itself additive. -/
instance monoidalPreadditive : MonoidalPreadditive (RightExactLinearFunctor k C C) where
  whiskerLeft_zero {X Y Z} := by
    let : X.obj.Additive := rightExactFunctor_le_additiveFunctor C C _ X.property.1
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext A
    exact X.obj.map_zero (Y.obj.obj A) (Z.obj.obj A)
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add {X Y Z} f g := by
    let : X.obj.Additive := rightExactFunctor_le_additiveFunctor C C _ X.property.1
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext A
    exact X.obj.map_add (f := f.hom.app A) (g := g.hom.app A)
  add_whiskerRight _ _ := rfl

/-- Composition is `k`-linear in the natural transformations in either factor. -/
instance monoidalLinear : MonoidalLinear k (RightExactLinearFunctor k C C) where
  whiskerLeft_smul X {_ _} r f := by
    let : X.obj.Linear k := X.property.2
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext A
    exact X.obj.map_smul r (f.hom.app A)
  smul_whiskerRight _ {_ _} _ _ := rfl

end RightExactLinearFunctor
end CatLib
