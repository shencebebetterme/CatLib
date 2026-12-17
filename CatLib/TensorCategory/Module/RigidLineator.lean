/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:36:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionDualAdjunction
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Lax module functors over a rigid acting category

For a dual pair `X,Y`, the action adjunction `Y ⊙ (−) ⊣ X ⊙ (−)` makes the
lineator for `X` invertible. Its inverse is the mate of the lineator for `Y`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace ModuleLineator
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  [Category* N] [MonoidalLeftAction C N] (F : M ⥤ N) [F.LaxLeftLinear C]
  (X Y : C) [ExactPairing X Y]

/-- Passing the two lineators through the acted cup yields `F(coev ⊙ m)` with the unit constraints. -/
@[reassoc] theorem unit (m : M) :
    (actionDualAdjunction N X Y).unit.app (F.obj m) ≫
      X ⊴ₗ μₗ F Y m ≫ μₗ F X (Y ⊙ₗ m) = F.map ((actionDualAdjunction M X Y).unit.app m) := by
  change ((λₗ[C] (F.obj m)).inv ≫ (η_ X Y) ⊵ₗ F.obj m ≫ (αₗ X Y (F.obj m)).hom) ≫ _ =
    F.map ((λₗ[C] m).inv ≫ (η_ X Y) ⊵ₗ m ≫ (αₗ X Y m).hom)
  simp only [Category.assoc, ← μₗ_associativity, μₗ_naturality_left_assoc, μₗ_unitality_inv_assoc,
    Functor.map_comp]

/-- Passing the two lineators through the acted cap gives the target counit. -/
@[reassoc] theorem counit (m : M) :
    Y ⊴ₗ μₗ F X m ≫ μₗ F Y (X ⊙ₗ m) ≫ F.map ((actionDualAdjunction M X Y).counit.app m) =
      (actionDualAdjunction N X Y).counit.app (F.obj m) := by
  change _ = (αₗ Y X (F.obj m)).inv ≫ (ε_ X Y) ⊵ₗ F.obj m ≫ (λₗ[C] (F.obj m)).hom
  change _ ≫ _ ≫ F.map ((αₗ Y X m).inv ≫ (ε_ X Y) ⊵ₗ m ≫ (λₗ[C] m).hom) = _
  simp only [Functor.map_comp, μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc,
    ← μₗ_unitality]

/-- The mate of the lineator for `Y` sends `F(X ⊙ m) → X ⊙ F(m)`. -/
def inverse (m : M) : F.obj (X ⊙ₗ m) ⟶ X ⊙ₗ F.obj m :=
  (actionDualAdjunction N X Y).homEquiv _ _
    (μₗ F Y (X ⊙ₗ m) ≫ F.map ((actionDualAdjunction M X Y).counit.app m))

theorem hom_inv (m : M) : μₗ F X m ≫ inverse F X Y m = 𝟙 _ := by
  let a := actionDualAdjunction N X Y
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_naturality_left_symm]
  change _ ≫ (a.homEquiv _ _).symm ((a.homEquiv _ _) _) = _
  erw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, (actionLeft N Y).map_id, Category.id_comp]
  exact counit F X Y m

theorem inv_hom (m : M) : inverse F X Y m ≫ μₗ F X m = 𝟙 _ := by
  let a := actionDualAdjunction M X Y
  let b := actionDualAdjunction N X Y
  change (b.homEquiv _ _ (μₗ F Y (X ⊙ₗ m) ≫ F.map (a.counit.app m))) ≫ μₗ F X m = _
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, Category.assoc]
  change b.unit.app _ ≫ X ⊴ₗ μₗ F Y (X ⊙ₗ m) ≫ (X ⊴ₗ F.map (a.counit.app m) ≫ μₗ F X m) = _
  erw [μₗ_naturality_right F X (a.counit.app m), unit_assoc]
  exact (F.map_comp _ _).symm.trans ((congrArg F.map (a.right_triangle_components m)).trans (F.map_id _))

/-- The lineator `X ⊙ Fm → F(X ⊙ m)` is an isomorphism as soon as `X` has a right dual. -/
def iso (m : M) : X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m) :=
  ⟨μₗ F X m, inverse F X Y m, hom_inv F X Y m, inv_hom F X Y m⟩

/-- Any lax module functor out of a right-rigid action is strong, with its original lineator. -/
@[instance_reducible] def strong [RightRigidCategory C] : F.LeftLinear C := by
  letI (X : C) (m : M) : IsIso (μₗ F X m) := (iso F X (Xᘁ) m).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (C := C) F

end ModuleLineator

namespace ModuleColineator
open Functor.OplaxLeftLinear
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
  [Category* N] [MonoidalLeftAction C N] (F : M ⥤ N) [F.OplaxLeftLinear C]
  (Y X : C) [ExactPairing Y X]

/-- An oplax lineator carries an acted cup to the cup in the target module category. -/
@[reassoc] theorem unit (m : M) :
    F.map ((actionDualAdjunction M Y X).unit.app m) ≫ δₗ F Y (X ⊙ₗ m) ≫ Y ⊴ₗ δₗ F X m =
      (actionDualAdjunction N Y X).unit.app (F.obj m) := by
  change F.map ((λₗ[C] m).inv ≫ (η_ Y X) ⊵ₗ m ≫ (αₗ Y X m).hom) ≫ _ =
    (λₗ[C] (F.obj m)).inv ≫ (η_ Y X) ⊵ₗ F.obj m ≫ (αₗ Y X (F.obj m)).hom
  simp only [Functor.map_comp, Category.assoc, ← δₗ_associativity,
    δₗ_naturality_left_assoc, ← δₗ_unitality_inv_assoc]

/-- Applying the two oplax comparisons and the acted cap recovers `F(ev ⊙ m)`. -/
@[reassoc] theorem counit (m : M) :
    δₗ F X (Y ⊙ₗ m) ≫ X ⊴ₗ δₗ F Y m ≫ (actionDualAdjunction N Y X).counit.app (F.obj m) =
      F.map ((actionDualAdjunction M Y X).counit.app m) := by
  change _ ≫ _ ≫ ((αₗ X Y (F.obj m)).inv ≫ (ε_ Y X) ⊵ₗ F.obj m ≫ (λₗ[C] (F.obj m)).hom) =
    F.map ((αₗ X Y m).inv ≫ (ε_ Y X) ⊵ₗ m ≫ (λₗ[C] m).hom)
  simp only [Functor.map_comp, δₗ_associativity_inv_assoc, ← δₗ_naturality_left_assoc,
    δₗ_unitality_hom]

/-- Bending the left dual `Y` gives the inverse `X ⊙ F(m) → F(X ⊙ m)` to the oplax lineator. -/
def inverse (m : M) : X ⊙ₗ F.obj m ⟶ F.obj (X ⊙ₗ m) :=
  ((actionDualAdjunction N Y X).homEquiv _ _).symm
    (F.map ((actionDualAdjunction M Y X).unit.app m) ≫ δₗ F Y (X ⊙ₗ m))

theorem inv_hom (m : M) : inverse F Y X m ≫ δₗ F X m = 𝟙 _ := by
  let b := actionDualAdjunction N Y X
  apply (b.homEquiv _ _).injective
  erw [b.homEquiv_naturality_right]
  change (b.homEquiv _ _) ((b.homEquiv _ _).symm _) ≫ _ = _
  erw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, (actionLeft N Y).map_id, Category.comp_id, Category.assoc]
  exact unit F Y X m

theorem hom_inv (m : M) : δₗ F X m ≫ inverse F Y X m = 𝟙 _ := by
  let a := actionDualAdjunction M Y X
  let b := actionDualAdjunction N Y X
  change δₗ F X m ≫ (b.homEquiv _ _).symm (F.map (a.unit.app m) ≫ δₗ F Y (X ⊙ₗ m)) = _
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  change δₗ F X m ≫ X ⊴ₗ F.map (a.unit.app m) ≫ X ⊴ₗ δₗ F Y (X ⊙ₗ m) ≫ b.counit.app _ = _
  erw [← δₗ_naturality_right_assoc, counit, ← F.map_comp]
  exact (congrArg F.map (a.left_triangle_components m)).trans (F.map_id _)

/-- The oplax lineator at an object with a left dual is an isomorphism. -/
def iso (m : M) : F.obj (X ⊙ₗ m) ≅ X ⊙ₗ F.obj m :=
  ⟨δₗ F X m, inverse F Y X m, hom_inv F Y X m, inv_hom F Y X m⟩

/-- Inverting each colineator preserves the oplax structure and gives `μₗ = δₗ⁻¹`. -/
@[instance_reducible] def strongOfIsIso [∀ (X : C) (m : M), IsIso (δₗ F X m)] :
    F.LeftLinear C := by
  refine {
    μₗ := fun X m => inv (δₗ F X m)
    μₗ_naturality_left := ?_
    μₗ_naturality_right := ?_
    μₗ_associativity := ?_
    μₗ_unitality := ?_
    μₗ_comp_δₗ := fun _ _ => IsIso.inv_hom_id _
    δₗ_comp_μₗ := fun _ _ => IsIso.hom_inv_id _ }
  · intro X Y f m
    apply (cancel_mono (δₗ F Y m)).mp
    simp
  · intro X m n f
    apply (cancel_mono (δₗ F X n)).mp
    simp
  · intro X Y m
    apply (cancel_epi (δₗ F (X ⊗ Y) m)).mp
    simp [δₗ_associativity_assoc]
  · intro m
    apply (cancel_epi (δₗ F (𝟙_ C) m)).mp
    simp

/-- An oplax module functor over a left-rigid category is strong. -/
@[instance_reducible] def strong [LeftRigidCategory C] : F.LeftLinear C := by
  letI (X : C) (m : M) : IsIso (δₗ F X m) := (iso F (ᘁX) X m).isIso_hom
  exact strongOfIsIso (C := C) F

end ModuleColineator
end CatLib
