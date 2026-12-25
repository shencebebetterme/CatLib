/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:54:14 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Torsion
public import CatLib.CategoryTheory.Linear.ModuleObjects.Families
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Data.ZMod.Basic

/-! # Finite free failure of Proposition 3 over the integers
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

open MonoidalCategory
open scoped ModuleCat
namespace PositiveCharacteristic

variable (R : Type) [CommRing R]

abbrev Modules := ModuleCat.{0} R

scoped instance linear : MonoidalLinear ℤ (Modules R) where
  whiskerLeft_smul X _ _ _ _ := (tensorLeft X).map_zsmul
  smul_whiskerRight _ _ _ _ X := (tensorRight X).map_zsmul

scoped instance action : MonoidalLeftAction (ModuleCat.{0} ℤ) (Modules R) :=
  (Copower.presented ℤ (Modules R)).action

scoped instance linearId : (𝟭 (Modules R)).LeftLinear (ModuleCat.{0} ℤ) :=
  let p := (Copower.presented ℤ (Modules R)).generators
  Copower.leftLinear p p (𝟭 (Modules R))

theorem hypotheses :
    Nonempty (Abelian (Modules R)) ∧
    Nonempty (𝟭 (Modules R)).Monoidal ∧
    Nonempty ((𝟭 (Modules R)).LeftLinear (ModuleCat.{0} ℤ)) ∧
    PreservesFiniteColimits (𝟭 (Modules R)) ∧
    ∀ X : Modules R, PreservesFiniteColimits (tensorLeft X) ∧
      PreservesFiniteColimits (tensorRight X) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance,
    fun _ => ⟨inferInstance, inferInstance⟩⟩

theorem id_torsion (r : ℤ) (h : (r : R) = 0) :
    r • (1 : End (𝟭 (Modules R))) = 0 := by
  apply End.ext
  rw [End.smul_asHom, End.one_asHom, End.zero_asHom]
  apply NatTrans.ext
  funext X
  rw [NatTrans.app_smul, NatTrans.id_app, NatTrans.app_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change r • x = 0
  rw [← Int.cast_smul_eq_zsmul R, h, zero_smul]

theorem id_ne_zero [Nontrivial R] : (1 : End (𝟭 (Modules R))) ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : R) ≠ 0) (congrArg (fun f : End (𝟭 (Modules R)) =>
    (f.asHom.app (ModuleCat.of R R)).hom (1 : R)) h)

theorem obstruction [Nontrivial R] (r : ℤ) (hr : r ≠ 0) (h : (r : R) = 0) :
    ¬ Function.Surjective
      (baseChange ℤ (Relations.Test (fun _ : Fin 1 => r)) (𝟭 (Modules R))) :=
  Relations.torsion_obstruction ℤ r hr _ (id_ne_zero R) (id_torsion R r h)

/-- The free rank-four coefficient algebra on 1, u, v, z with uv = 2z
detects the torsion of the identity on modules over the two-element field. -/
theorem counterexample :
    let K := Relations.Test (fun _ : Fin 1 => (2 : ℤ))
    Module.Finite ℤ K ∧ Module.Free ℤ K ∧
      ¬ Function.Surjective (baseChange ℤ K (𝟭 (Modules (ZMod 2)))) := by
  intro K
  exact ⟨inferInstance, inferInstance, obstruction (ZMod 2) 2 (by decide) (by decide)⟩

end PositiveCharacteristic

end CatLib.ModuleObjects
