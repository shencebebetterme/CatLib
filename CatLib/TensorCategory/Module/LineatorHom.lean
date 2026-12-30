/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:45:32 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.TensorCategory.Module.LineatorUnit
public import CatLib.TensorCategory.Module.RightLinearOpposite

/-! # Left and right lineators from forward associativity squares

One unitality argument applies to both actions. For a right action the
left action of the reversed monoidal category interchanges the two
tensor factors. Source and target need not be the same module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleLineator
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- Keep an explicitly supplied inverse lineator. This makes passage to
the opposite action twice compute on both structure maps. -/
@[instance_reducible] def withInverse [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : M ⥤ N) [F.LeftLinear C] (g : ∀ (X : C) (m : M), F.obj (X ⊙ₗ m) ⟶ X ⊙ₗ F.obj m)
    (h : ∀ X m, g X m = δₗ F X m) : F.LeftLinear C where
  δₗ := g
  δₗ_naturality_left f m := by rw [h,h]; exact δₗ_naturality_left F f m
  δₗ_naturality_right X _ _ f := by rw [h,h]; exact δₗ_naturality_right F X f
  δₗ_associativity X Y m := by rw [h,h,h]; exact δₗ_associativity F X Y m
  δₗ_unitality_inv m := by rw [h]; exact δₗ_unitality_inv F m
  μₗ_comp_δₗ X m := by rw [h]; exact μₗ_comp_δₗ F X m
  δₗ_comp_μₗ X m := by rw [h]; exact δₗ_comp_μₗ F X m

/-- A natural invertible lineator compatible with the forward left
associator gives a module functor. The unit square is automatic. -/
@[instance_reducible] def ofTensorHom [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (F : M ⥤ N) (e : ∀ (X : C) (m : M), X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m))
    (left : ∀ {X Y : C} (f : X ⟶ Y) (m : M),
      f ⊵ₗ F.obj m ≫ (e Y m).hom = (e X m).hom ≫ F.map (f ⊵ₗ m))
    (right : ∀ (X : C) {m n : M} (g : m ⟶ n),
      X ⊴ₗ F.map g ≫ (e X n).hom = (e X m).hom ≫ F.map (X ⊴ₗ g))
    (assoc : ∀ (X Y : C) (m : M),
      (e (X ⊗ Y) m).hom ≫ F.map (αₗ X Y m).hom =
        (αₗ X Y (F.obj m)).hom ≫ X ⊴ₗ (e Y m).hom ≫ (e X (Y ⊙ₗ m)).hom) :
    F.LeftLinear C := by
  letI := ofTensor F e left right fun X Y m => by
    apply (cancel_mono (F.map (αₗ X Y m).hom)).mp
    rw [Category.assoc,assoc,Iso.inv_hom_id_assoc,Category.assoc,Category.assoc,
      ← F.map_comp,Iso.inv_hom_id,F.map_id,Category.comp_id]
  exact withInverse F (fun X m => (e X m).inv)
    (fun X m => by
      apply (cancel_epi (e X m).hom).mp
      exact (e X m).hom_inv_id.trans (μₗ_comp_δₗ F X m).symm)

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- The same criterion for a right action, with the input in its original order. -/
@[instance_reducible] def ofRightTensorHom [MonoidalRightAction C M] [MonoidalRightAction C N]
    (F : M ⥤ N) (e : ∀ (m : M) (X : C), F.obj m ⊙ᵣ X ≅ F.obj (m ⊙ᵣ X))
    (right : ∀ (m : M) {X Y : C} (f : X ⟶ Y),
      F.obj m ⊴ᵣ f ≫ (e m Y).hom = (e m X).hom ≫ F.map (m ⊴ᵣ f))
    (left : ∀ {m n : M} (g : m ⟶ n) (X : C),
      F.map g ⊵ᵣ X ≫ (e n X).hom = (e m X).hom ≫ F.map (g ⊵ᵣ X))
    (assoc : ∀ (m : M) (X Y : C),
      (e m (X ⊗ Y)).hom ≫ F.map (αᵣ m X Y).hom =
        (αᵣ (F.obj m) X Y).hom ≫ (e m X).hom ⊵ᵣ Y ≫ (e (m ⊙ᵣ X) Y).hom) :
    F.RightLinear C :=
  ModuleFunctor.toRightLinear (D := C) {
    toFunctor := F
    linear := ofTensorHom (C := Cᴹᵒᵖ) F (fun X m => e m X.unmop)
      (fun f m => right m f.unmop) (fun X _ _ g => left g X.unmop)
      (fun X Y m => assoc m Y.unmop X.unmop) }

end CatLib.ModuleLineator
