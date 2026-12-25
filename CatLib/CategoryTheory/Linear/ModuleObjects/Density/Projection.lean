/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:39:18 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Fold


/-! # The balancing projection is independent of parenthesization
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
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
open CatLib.TensorNerve
open scoped TensorProduct

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
  [PreservesFiniteColimits F] {n m : ℕ}
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Prod
local notation "H" => lift k K F
local notation "L" => CategoryTheory.Functor.obj (lift k K F)

variable (A : ModuleObjects k K D)

theorem fold_commutes (X : Fin n → ModuleObjects k K C) :
    foldProjection k K F A X ≫ hom ((foldIso H n).hom.app (A,X)) =
      (foldIso F n).hom.app (A.obj, ground X) ≫
        A.obj ◁ F.map (quotient X) ≫ q A (L (word X)) := by
  induction n generalizing A with
  | zero =>
    rw [quotient_zero, foldProjection]
    erw [id_comp]
    exact fold_empty k K F A
  | succ n ih =>
    let Y : Fin n → ModuleObjects k K C := fun i => X i.succ
    let a := X 0
    rw [quotient_succ X]
    change ((fold F n).map (q A (L a) ×ₘ 𝟙 (ground Y)) ≫
        foldProjection k K F (A ⊗ L a) Y) ≫
        hom ((foldIso H n).hom.app (A ⊗ L a, Y) ≫
          (α_ A (L a) (L (word Y))).hom ≫ A ◁ μ H a (word Y)) =
      ((foldIso F n).hom.app (A.obj ⊗ F.obj a.obj, ground Y) ≫
        (α_ A.obj (F.obj a.obj) (F.obj (word (ground Y)))).hom ≫
          A.obj ◁ μ F a.obj (word (ground Y))) ≫ _
    erw [hom_comp, assoc, ← assoc (foldProjection k K F (A ⊗ L a) Y), ih (A ⊗ L a) Y, assoc,
      fold_natural_assoc F _ (ground Y), assoc, assoc,
      fold_step k K F A a (word Y) (quotient Y)]
    rfl

theorem start_commutes (X Y : ModuleObjects k K C) {R : C} (v : R ⟶ Y.obj) :
    (L X).obj ◁ F.map v ≫ q (L X) (L Y) ≫ hom (μ H X Y) =
      μ F X.obj R ≫ F.map (X.obj ◁ v ≫ q X Y) := by
  rw [lift_μ, F.map_comp]
  exact μ_natural_right_assoc F X.obj v _

/-- In positive degrees the projection is exactly the iterated binary
projection on the images. -/
theorem powerProjection_succ (X : Fin (n+1) → ModuleObjects k K C) :
    powerProjection k K F X = foldProjection k K F (L (X 0)) (fun i => X i.succ) := by
  let a := X 0
  let Y : Fin n → ModuleObjects k K C := fun i => X i.succ
  let j := (powerIso H (n+1)).app X
  have : IsIso (hom j.hom) := inferInstanceAs (IsIso ((forget k K D).map j.hom))
  apply (cancel_mono (hom j.hom)).mp
  unfold powerProjection
  rw [assoc, assoc, ← hom_comp]
  change _ ≫ _ ≫ hom (j.inv ≫ j.hom) = _
  rw [j.inv_hom_id, hom_id, comp_id, quotient_succ X]
  change ((foldIso F n).hom.app (F.obj a.obj, ground Y) ≫ μ F a.obj (word (ground Y))) ≫ _ =
    foldProjection k K F (L a) Y ≫
      hom ((foldIso H n).hom.app (L a,Y) ≫ μ H a (word Y))
  erw [hom_comp, ← assoc (foldProjection _ _ _ _ _), fold_commutes, assoc, assoc, assoc,
    start_commutes k K F a (word Y) (quotient Y)]
  rfl

theorem powerProjection_zero (X : Fin 0 → ModuleObjects k K C) :
    powerProjection k K F X = gen k K (𝟙_ D) := by
  rw [powerProjection, quotient_zero]
  change ε F ≫ F.map (gen k K (𝟙_ C)) ≫ hom (CategoryTheory.Functor.OplaxMonoidal.η H) = _
  rw [← assoc, ← lift_ε, assoc, ← hom_comp, CategoryTheory.Functor.Monoidal.ε_η,
    hom_id]
  exact comp_id _

theorem powerProjection_one (X : Fin 1 → ModuleObjects k K C) :
    powerProjection k K F X = 𝟙 (F.obj (X 0).obj) := powerProjection_succ k K F X

theorem powerProjection_two (X : Fin 2 → ModuleObjects k K C) :
    powerProjection k K F X = q (L (X 0)) (L (X 1)) := by
  rw [powerProjection_succ]
  exact comp_id _

end CatLib.ModuleObjects.Density
