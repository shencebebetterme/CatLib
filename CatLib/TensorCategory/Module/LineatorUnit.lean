/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:13:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Automatic unitality for invertible module functor comparisons -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleLineator
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    (s : ∀ (X : C) (m : M), X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m))
    (l : ∀ {X Y : C} (f : X ⟶ Y) (m : M),
      f ⊵ₗ F.obj m ≫ (s Y m).hom = (s X m).hom ≫ F.map (f ⊵ₗ m))
    (r : ∀ (X : C) {m n : M} (f : m ⟶ n),
      X ⊴ₗ F.map f ≫ (s X n).hom = (s X m).hom ≫ F.map (X ⊴ₗ f))
    (a : ∀ (X Y : C) (m : M),
      (αₗ X Y (F.obj m)).inv ≫ (s (X ⊗ Y) m).hom =
        X ⊴ₗ (s Y m).hom ≫ (s X (Y ⊙ₗ m)).hom ≫ F.map (αₗ X Y m).inv)
include l r a in
theorem unitality_of_tensor (m : M) :
    (λₗ[C] (F.obj m)).hom = (s (𝟙_ C) m).hom ≫ F.map (λₗ[C] m).hom := by
  let I := 𝟙_ C
  apply (cancel_epi (λₗ[C] _).hom).mp
  rw [actionUnitIso_hom_naturality,actionUnitIso_hom_naturality (C := C) (_ ≫ _)]
  apply congrArg (· ≫ (λₗ[C] _).hom)
  apply (cancel_mono (s I m).hom).mp
  have t := l (ρ_ I).hom m
  rw [rightUnitor_actionHom,rightUnitor_actionHom,F.map_comp,Category.assoc] at t
  have u := congrArg ((αₗ I I (F.obj m)).inv ≫ ·) t
  rw [Iso.inv_hom_id_assoc,← Category.assoc,a,Category.assoc,Category.assoc,
    ← F.map_comp_assoc (αₗ I I m).inv,Iso.inv_hom_id,F.map_id,Category.id_comp] at u
  rw [actionHomRight_comp,Category.assoc,r]
  exact u

include l r a in
@[instance_reducible] def ofTensor : F.LeftLinear C := by
  letI : F.LaxLeftLinear C := {
    μₗ X m := (s X m).hom
    μₗ_naturality_left := fun f m => l f m
    μₗ_naturality_right := fun X _ _ f => r X f
    μₗ_associativity X Y m := by
      apply (cancel_epi (αₗ X Y (F.obj m)).inv).mp
      rw [Iso.inv_hom_id_assoc,← Category.assoc,a,Category.assoc,Category.assoc,
        ← F.map_comp,Iso.inv_hom_id,F.map_id,Category.comp_id]
    μₗ_unitality := unitality_of_tensor F s l r a }
  letI (X : C) (m : M) : IsIso (Functor.LaxLeftLinear.μₗ F X m) :=
    inferInstanceAs (IsIso (s X m).hom)
  exact ModuleInternalHom.leftLinearOfIsIso F
end CatLib.ModuleLineator
