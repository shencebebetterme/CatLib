/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:24:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.AdjointLineator
public import CatLib.TensorCategory.Module.BimoduleFunctors

/-! # Bimodule structure on a right adjoint

The two lineators are obtained by taking mates independently. To prove
mixed interchange, transpose across the adjunction, precompose with the
two invertible lineators of the left adjoint and use equivariance of
the counit for each action.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear ModuleAdjunction
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [BimoduleCategory C D M] [BimoduleCategory C D N]
  (F : BimoduleFunctor C D M N) {G : N ⥤ M} (a : F.toFunctor ⊣ G)
local notation "L" => F.toFunctor

section
variable [G.LeftLinear C] [G.LeftLinear Dᴹᵒᵖ]

set_option maxHeartbeats 850000 in
/-- The two counit squares force the mixed interchange square. -/
theorem interchange_of_counit
    (l : ∀ (X : C) (n : N), μₗ L X (G.obj n) ≫ F.toFunctor.map (μₗ G X n) ≫
      a.counit.app (X ⊙ₗ n) = X ⊴ₗ a.counit.app n)
    (r : ∀ (Y : D) (n : N), μₗ L (mop Y) (G.obj n) ≫ F.toFunctor.map (μₗ G (mop Y) n) ≫
      a.counit.app (n ⊙ᵣ Y) = a.counit.app n ⊵ᵣ Y)
    (X : C) (n : N) (Y : D) :
    μₗ (MonoidalRightAction.actionRight M Y) X (G.obj n) ≫
      μₗ G X n ⊵ᵣ Y ≫ μₗ G (mop Y) (X ⊙ₗ n) =
      X ⊴ₗ μₗ G (mop Y) n ≫ μₗ G X (n ⊙ᵣ Y) ≫
        G.map (μₗ (MonoidalRightAction.actionRight N Y) X n) := by
  apply (a.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  apply (cancel_epi (μₗ L X (G.obj n ⊙ᵣ Y))).mp
  apply (cancel_epi (X ⊴ₗ μₗ L (mop Y) (G.obj n))).mp
  have nat := a.counit.naturality (μₗ (MonoidalRightAction.actionRight N Y) X n)
  erw [← reassoc_of% F.interchange, ← reassoc_of% (μₗ_naturality_right L (mop Y) (μₗ G X n)),
    r, ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
    l, nat, ← reassoc_of% (μₗ_naturality_right L X (μₗ G (mop Y) n)), reassoc_of% l,
    ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc,
    Category.assoc (μₗ L (mop Y) (G.obj n)), r]
  exact μₗ_naturality_right (MonoidalRightAction.actionRight N Y) X (a.counit.app n) |>.symm

end


variable [RightRigidCategory C] [RightRigidCategory Dᴹᵒᵖ]

/-- Equip the given right adjoint with both strong lineators. -/
def adjoint : BimoduleFunctor C D N M := by
  letI := rightAdjointLinear (C := C) a
  letI := rightAdjointLinear (C := Dᴹᵒᵖ) a
  refine { toModuleFunctor := ⟨G⟩, interchange := interchange_of_counit F a ?_ ?_ }
  · intro X n
    change μₗ L X _ ≫ F.toFunctor.map (lineator a X n) ≫ _ = _
    rw [lineator_counit, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  · intro Y n
    change μₗ L (mop Y) _ ≫ F.toFunctor.map (lineator a (mop Y) n) ≫
      a.counit.app (mop Y ⊙ₗ n) = mop Y ⊴ₗ a.counit.app n
    rw [lineator_counit, Functor.LeftLinear.μₗ_comp_δₗ_assoc]

/-- The adjunction unit is simultaneously left and right equivariant. -/
def adjointUnit : id C D M ⟶ F.comp (F.adjoint a) :=
  ⟨a.unit, (moduleUnit (P := F.toModuleFunctor) (Q := (F.adjoint a).toModuleFunctor)
    a (lineator_counit a)).comm, (moduleUnit (P := F.asRight) (Q := (F.adjoint a).asRight)
    a (lineator_counit a)).comm⟩

/-- The same is true of the adjunction counit. -/
def adjointCounit : (F.adjoint a).comp F ⟶ id C D N :=
  ⟨a.counit, (moduleCounit (P := F.toModuleFunctor) (Q := (F.adjoint a).toModuleFunctor)
    a (lineator_counit a)).comm, (moduleCounit (P := F.asRight) (Q := (F.adjoint a).asRight)
    a (lineator_counit a)).comm⟩

/-- Left triangle in the category of bimodule functors. -/
theorem adjoint_left_triangle :
    whiskerRight (F.adjointUnit a) F ≫ (associator F (F.adjoint a) F).hom ≫
      whiskerLeft F (F.adjointCounit a) = (leftUnitor F).hom ≫ (rightUnitor F).inv := by
  apply Hom.ext
  apply NatTrans.ext
  funext m
  change F.toFunctor.map (a.unit.app m) ≫ 𝟙 _ ≫ a.counit.app _ = 𝟙 _ ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp]
  exact a.left_triangle_components m

/-- Right triangle in the category of bimodule functors. -/
theorem adjoint_right_triangle :
    whiskerLeft (F.adjoint a) (F.adjointUnit a) ≫ (associator (F.adjoint a) F (F.adjoint a)).inv ≫
      whiskerRight (F.adjointCounit a) (F.adjoint a) =
        (rightUnitor (F.adjoint a)).hom ≫ (leftUnitor (F.adjoint a)).inv := by
  apply Hom.ext
  apply NatTrans.ext
  funext n
  change a.unit.app (G.obj n) ≫ 𝟙 _ ≫ G.map (a.counit.app n) = 𝟙 _ ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp]
  exact a.right_triangle_components n

end CatLib.BimoduleFunctor
