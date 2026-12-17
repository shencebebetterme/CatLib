/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalHomDuality
public import CatLib.TensorCategory.Module.ModuleFunctors

/-! # The internal Hom module functor (§7.9.5) -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
variable {m : M} {H : M → C} (h : ∀ n, ModuleInternalHom C m n (H n))

private theorem ev_apply {T : C} {n : M} (q : T ⟶ H n) :
    (h n).homEquiv q = q ⊵ₗ m ≫ (h n).eval := (h n).homEquiv_eq _

private theorem ev_ext {T : C} {n : M} {a b : T ⟶ H n}
    (e : a ⊵ₗ m ≫ (h n).eval = b ⊵ₗ m ≫ (h n).eval) : a = b :=
  (h n).homEquiv.injective (by rwa [ev_apply, ev_apply])

private def postcompose {n p : M} (f : n ⟶ p) : H n ⟶ H p :=
  (h p).homEquiv.symm ((h n).eval ≫ f)

@[reassoc] private theorem postcompose_eval {n p : M} (f : n ⟶ p) :
    postcompose h f ⊵ₗ m ≫ (h p).eval = (h n).eval ≫ f := by
  rw [← ev_apply]
  exact Equiv.apply_symm_apply _ _

/-- Functoriality of the internal Hom in its target. -/
def functor : M ⥤ C where
  obj := H
  map f := (h _).homEquiv.symm ((h _).eval ≫ f)
  map_id n := by
    apply ev_ext h
    change postcompose h _ ⊵ₗ m ≫ _ = _
    simp [postcompose_eval]
  map_comp f g := by
    apply ev_ext h
    change postcompose h _ ⊵ₗ m ≫ _ = (postcompose h f ≫ postcompose h g) ⊵ₗ m ≫ _
    simp [postcompose_eval, postcompose_eval_assoc]

@[simp] theorem functor_obj (n : M) : (functor h).obj n = H n := rfl

@[reassoc] theorem functor_map_eval {n p : M} (f : n ⟶ p) :
    (functor h).map f ⊵ₗ m ≫ (h p).eval = (h n).eval ≫ f := postcompose_eval h f

variable [RightRigidCategory C]

/-- The canonical comparison from acting on the internal Hom to applying the
internal Hom after acting. -/
def lineator (X : C) (n : M) : X ⊗ H n ≅ H (X ⊙ₗ n) :=
  ((h n).actTarget X (Xᘁ)).uniqueUpToIso (h _)

@[reassoc] theorem lineator_eval (X : C) (n : M) :
    (lineator h X n).hom ⊵ₗ m ≫ (h _).eval = (αₗ X (H n) m).hom ≫ X ⊴ₗ (h n).eval := by
  rw [← ev_apply]
  change (h _).homEquiv ((h _).homEquiv.symm _) = _
  rw [Equiv.apply_symm_apply]
  exact (h n).actTarget_eval X (Xᘁ)

@[instance_reducible] def lax : (functor h).LaxLeftLinear C where
  μₗ := fun X n => (lineator h X n).hom
  μₗ_naturality_left {X Y} f n := by
    apply ev_ext h
    change (f ▷ H n ≫ (lineator h Y n).hom) ⊵ₗ m ≫ _ = ((lineator h X n).hom ≫ (functor h).map _) ⊵ₗ m ≫ _
    simp [lineator_eval, lineator_eval_assoc, functor_map_eval, whiskerRight_actionHomLeft,
      -actionHomLeft_action, action_exchange, Category.assoc]
  μₗ_naturality_right X {n p} f := by
    apply ev_ext h
    change (X ◁ (functor h).map f ≫ _) ⊵ₗ m ≫ _ = _
    simp [lineator_eval, lineator_eval_assoc, functor_map_eval, ← actionHomRight_comp, Category.assoc]
  μₗ_associativity X Y n := by
    apply ev_ext h
    change ((lineator h (X ⊗ Y) n).hom ≫ (functor h).map _) ⊵ₗ m ≫ _ =
      ((α_ X Y (H n)).hom ≫ X ◁ (lineator h Y n).hom ≫ (lineator h X (Y ⊙ₗ n)).hom) ⊵ₗ m ≫ _
    simp [lineator_eval, lineator_eval_assoc, functor_map_eval, ← actionHomRight_comp, Category.assoc,
      actionAssociator_hom]
  μₗ_unitality n := by
    apply ev_ext h
    change (λ_ (H n)).hom ⊵ₗ m ≫ _ = _
    simp [lineator_eval_assoc, functor_map_eval, Category.assoc]


section
open Functor.LaxLeftLinear

/-- A lax module functor whose structure maps are invertible is a module functor. -/
@[instance_reducible] def leftLinearOfIsIso {N : Type*} [Category* N] [MonoidalLeftAction C N]
    (F : M ⥤ N) [F.LaxLeftLinear C] [∀ (X : C) (m : M), IsIso (μₗ F X m)] : F.LeftLinear C where
  δₗ X n := inv (μₗ F X n)
  δₗ_naturality_left {X Y} f n := by
    apply (cancel_epi (μₗ F X n)).1
    simp [← μₗ_naturality_left_assoc]
  δₗ_naturality_right X {n p} f := by
    apply (cancel_epi (μₗ F X n)).1
    simp [← μₗ_naturality_right_assoc]
  δₗ_associativity X Y n := by
    apply (cancel_epi (μₗ F (X ⊗ Y) n)).1
    rw [IsIso.hom_inv_id_assoc, μₗ_associativity_assoc]
    simp [← actionHomRight_comp]
  δₗ_unitality_inv n := by
    apply (cancel_mono (μₗ F (𝟙_ C) n)).1
    simp [μₗ_unitality_inv]
  μₗ_comp_δₗ _ _ := IsIso.hom_inv_id _
  δₗ_comp_μₗ _ _ := IsIso.inv_hom_id _

/-- EGNO 7.9.5. After choosing the internal Hom from m into each target, these
objects and their natural comparison (7.25) assemble into a strong module functor. -/
def moduleFunctor : ModuleFunctor C M C := by
  let F := functor h
  letI : F.LaxLeftLinear C := lax h
  letI (X : C) (n : M) : IsIso (μₗ F X n) := (lineator h X n).isIso_hom
  exact { toFunctor := F, linear := leftLinearOfIsIso (C := C) F }

@[simp] theorem moduleFunctor_obj (n : M) : (moduleFunctor h).toFunctor.obj n = H n := rfl

end
end CatLib.ModuleInternalHom
