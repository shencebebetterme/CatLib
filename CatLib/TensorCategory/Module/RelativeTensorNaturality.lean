/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:30:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeTensorHom

/-! # Naturality of the relative tensor–Hom correspondence (EGNO 7.8.24)

The quotient map determines the action on morphisms. A map on the second
module acts contravariantly via its left adjoint mate. Thus the isomorphism
(7.17) is contravariant in the first module and covariant in the second
module and the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem uncurry_post {V N X Y : C} [HasLeftDual N]
    (z : V ⟶ X ⊗ N) (u : X ⟶ Y) :
    (tensorRightHomEquiv V (ᘁN) N Y).symm (z ≫ u ▷ N) =
      (tensorRightHomEquiv V (ᘁN) N X).symm z ≫ u := by
  apply (tensorRightHomEquiv V (ᘁN) N Y).injective
  rw [Equiv.apply_symm_apply, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]

/-- Naturality of the ordinary adjunction, including the change of dual pair. -/
private theorem uncurry_natural {U V N N' X Y : C} [HasLeftDual N] [HasLeftDual N']
    (s : U ⟶ V) (t : N' ⟶ N) (z : V ⟶ X ⊗ N') (u : X ⟶ Y) :
    (tensorRightHomEquiv U (ᘁN) N Y).symm (s ≫ z ≫ (u ⊗ₘ t)) =
      (s ⊗ₘ leftAdjointMate t) ≫ (tensorRightHomEquiv V (ᘁN') N' X).symm z ≫ u := by
  rw [tensorRightHomEquiv_symm_naturality, tensorHom_def' u t, ← Category.assoc z,
    uncurry_post, tensorHom_def s, Category.assoc]
  dsimp [tensorRightHomEquiv]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← leftAdjointMate_comp_evaluation, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]

variable [HasCoequalizers C] {A : C} [MonObj A] {M M' M'' N N' N'' : RightModules A}
    [HasLeftDual N.A] [HasLeftDual N'.A] [HasLeftDual N''.A]

/-- The map of relative tensor products induced by `f` and the dual of `g`.
Use (7.17) to define it, and compute it on the coequalizer map below. -/
def tensorDualMap (f : M ⟶ M') (g : N' ⟶ N) : tensorDual M N ⟶ tensorDual M' N' :=
  (relativeTensorHomEquiv M N _).symm
    (f ≫ relativeTensorHomEquiv M' N' _ (𝟙 _) ≫ tensorHom A (𝟙 _) g)

@[reassoc] theorem π_tensorDualMap (f : M ⟶ M') (g : N' ⟶ N) :
    tensorDualπ M N ≫ tensorDualMap f g =
      (f.f ⊗ₘ leftAdjointMate g.f) ≫ tensorDualπ M' N' := by
  rw [tensorDualMap, π_relativeTensorHomEquiv_symm]
  change (tensorRightHomEquiv M.A (ᘁN.A) N.A _).symm
    (f.f ≫ (relativeTensorHomEquiv M' N' _ (𝟙 _)).f ≫ (𝟙 _ ⊗ₘ g.f)) = _
  rw [uncurry_natural, relativeTensorHomEquiv_apply, Equiv.symm_apply_apply,
    Category.comp_id, Category.comp_id]

@[simp] theorem tensorDualMap_id (M N : RightModules A) [HasLeftDual N.A] :
    tensorDualMap (𝟙 M) (𝟙 N) = 𝟙 (tensorDual M N) := by
  apply (cancel_epi (tensorDualπ M N)).mp
  rw [π_tensorDualMap]
  change (𝟙 M.A ⊗ₘ leftAdjointMate (𝟙 N.A)) ≫ _ = _
  simp

theorem tensorDualMap_comp (f : M ⟶ M') (f' : M' ⟶ M'') (g : N' ⟶ N) (g' : N'' ⟶ N') :
    tensorDualMap (f ≫ f') (g' ≫ g) = tensorDualMap f g ≫ tensorDualMap f' g' := by
  apply (cancel_epi (tensorDualπ M N)).mp
  rw [π_tensorDualMap, π_tensorDualMap_assoc, π_tensorDualMap, ← Category.assoc,
    tensorHom_comp_tensorHom]
  change ((f.f ≫ f'.f) ⊗ₘ leftAdjointMate (g'.f ≫ g.f)) ≫ _ = _
  rw [comp_leftAdjointMate]

/-- Simultaneous naturality of (7.17) in both modules and the target. -/
theorem relativeTensorHomEquiv_naturality (f : M ⟶ M') (g : N' ⟶ N) {X Y : C}
    (z : tensorDual M' N' ⟶ X) (u : X ⟶ Y) :
    relativeTensorHomEquiv M N Y (tensorDualMap f g ≫ z ≫ u) =
      f ≫ relativeTensorHomEquiv M' N' X z ≫ tensorHom A u g := by
  apply Monad.Algebra.Hom.ext
  rw [relativeTensorHomEquiv_apply, π_tensorDualMap_assoc]
  apply (tensorRightHomEquiv M.A (ᘁN.A) N.A Y).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (tensorRightHomEquiv M.A (ᘁN.A) N.A Y).symm
    (f.f ≫ (relativeTensorHomEquiv M' N' X z).f ≫ (u ⊗ₘ g.f))
  rw [uncurry_natural, relativeTensorHomEquiv_apply, Equiv.symm_apply_apply, Category.assoc]

/-- Tensor with the left module dual of a fixed right module. -/
def tensorDualFunctor (N : RightModules A) [HasLeftDual N.A] : RightModules A ⥤ C where
  obj M := tensorDual M N
  map f := tensorDualMap f (𝟙 N)
  map_id M := tensorDualMap_id M N
  map_comp f g := by
    simpa only [Category.id_comp] using tensorDualMap_comp f g (𝟙 N) (𝟙 N)

/-- Adjunction form of (7.17), with right adjoint the action on `N` from 7.8.10. -/
def tensorDualAdjunction (N : RightModules A) [HasLeftDual N.A] :
    tensorDualFunctor N ⊣ MonoidalLeftAction.actionRight C N :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun M X => relativeTensorHomEquiv M N X
    homEquiv_naturality_left_symm := by
      intro M M' X f g
      apply (relativeTensorHomEquiv M N X).injective
      have hid : tensorHom A (𝟙 X) (𝟙 N) = 𝟙 (tensorModule A X N) := by
        ext
        simp [tensorHom]
      have h := relativeTensorHomEquiv_naturality f (𝟙 N)
        ((relativeTensorHomEquiv M' N X).symm g) (𝟙 X)
      rw [Category.comp_id, Equiv.apply_symm_apply, hid, Category.comp_id] at h
      exact ((relativeTensorHomEquiv M N X).apply_symm_apply (f ≫ g)).trans h.symm
    homEquiv_naturality_right := by
      intro M X Y f g
      have h := relativeTensorHomEquiv_naturality (𝟙 M) (𝟙 N) f g
      rw [tensorDualMap_id, Category.id_comp, Category.id_comp] at h
      exact h }

end CatLib.RightModules
