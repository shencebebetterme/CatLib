/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:37:28 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.PowerFormula


/-! # Iterating the binary balancing map on images
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CatLib.TensorNerve
open scoped CategoryTheory.Prod

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {n : ℕ}

@[reassoc] theorem fold_natural {B G : D} (f : B ⟶ G) (X : Fin n → C) :
    (fold F n).map (f ×ₘ 𝟙 X) ≫ (foldIso F n).hom.app (G,X) =
      (foldIso F n).hom.app (B,X) ≫ f ▷ F.obj (word X) := by
  have e := (foldIso F n).hom.naturality (f ×ₘ 𝟙 X)
  change _ = _ ≫ (f ⊗ₘ (evaluated F n).map (𝟙 X)) at e
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at e
  exact e

end

variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
  [PreservesFiniteColimits F] {n m : ℕ}
open CategoryTheory.Functor.LaxMonoidal
local notation "H" => lift k K F
local notation "L" => CategoryTheory.Functor.obj (lift k K F)

variable (A : ModuleObjects k K D)

/-- Successively impose the balancing relations from the left. -/
def foldProjection : {n : ℕ} → (A : ModuleObjects k K D) → (X : Fin n → ModuleObjects k K C) →
    (fold F n).obj (A.obj, ground X) ⟶ ((fold H n).obj (A, X)).obj
  | 0, _, _ => 𝟙 _
  | n+1, A, X =>
    (fold F n).map (q A (L (X 0)) ×ₘ 𝟙 (ground (fun i => X i.succ))) ≫
      foldProjection (A ⊗ L (X 0)) (fun i => X i.succ)

theorem fold_empty :
    hom ((ρ_ A).inv ≫ A ◁ ε H) =
      ((ρ_ A.obj).inv ≫ A.obj ◁ ε F) ≫ A.obj ◁ F.map (gen k K (𝟙_ C)) ≫
        q A (L (𝟙_ _)) := by
  change hom (rightUnit A).inv ≫ hom (A ◁ ε H) = _
  rw [rightUnit_inv, rightGen, assoc, assoc]
  erw [q_whiskerLeft, ← whiskerLeft_comp_assoc, lift_ε, whiskerLeft_comp, assoc, assoc]

theorem fold_step (X Y : ModuleObjects k K C) {R : C} (v : R ⟶ Y.obj) :
    q A (L X) ▷ F.obj R ≫ (A ⊗ L X).obj ◁ F.map v ≫
        q (A ⊗ L X) (L Y) ≫ hom ((α_ A (L X) (L Y)).hom ≫ A ◁ μ H X Y) =
      ((α_ A.obj (F.obj X.obj) (F.obj R)).hom ≫ A.obj ◁ μ F X.obj R) ≫
        A.obj ◁ F.map (X.obj ◁ v ≫ q X Y) ≫ q A (L (X ⊗ Y)) := by
  erw [hom_comp, ← whisker_exchange_assoc, q_associator_assoc A (L X) (L Y), q_whiskerLeft]
  erw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (A.obj) (q _ _),
    lift_μ, F.map_comp, whiskerLeft_comp, whiskerLeft_comp, assoc, assoc, assoc,
    ← whiskerLeft_comp_assoc (A.obj) (F.obj _ ◁ _), μ_natural_right,
    whiskerLeft_comp, assoc]
  rfl

end CatLib.ModuleObjects.Density
