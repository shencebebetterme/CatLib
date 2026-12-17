/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:23:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeDeequivariantization
public import CatLib.TensorCategory.Module.ModuleBaseChange
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Trivialization by a larger algebra

Extending scalars carries free modules to free modules. In particular,
if the free A-module on X splits into copies of A, then the free B-module
on X splits into copies of B for any algebra extension A → B.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k C : Type*} [Field k] [Category* C] [FusionCategory k C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B]

/-- An extension of connected étale algebras preserves the objects
trivialized by free induction. -/
theorem free_sum_of_extension (i : A ⟶ B) [IsMonHom i]
    (a : IsConnectedEtaleAlgebraObject k A) (b : IsConnectedEtaleAlgebraObject k B) (X : C)
    (h : IsSumOfTensorUnits ((rightModuleMonad A).free.obj X)) :
    IsSumOfTensorUnits ((rightModuleMonad B).free.obj X) := by
  let := fusion k A a
  let := fusion k B b
  let R := restrictScalars i
  let : R.Additive := ⟨by intros; rfl⟩
  let : R.Linear k := ⟨by intros; rfl⟩
  let (M : RightModules B) : Projective M :=
    projective_of_semisimple (semisimple_of_fusion k b.1.2) M
  let := (exact_of_all_projective R).1
  let : R.IsRightAdjoint := FiniteLeftAdjoint.isRightAdjoint k R
  let L := R.leftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  let : L.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let adj := (freeAdjunction A).comp (Adjunction.ofIsRightAdjoint R)
  let e : (rightModuleMonad A).free ⋙ L ≅ (rightModuleMonad B).free :=
    Adjunction.leftAdjointUniq adj (freeAdjunction B)
  let u : L.obj (𝟙_ (RightModules A)) ≅ 𝟙_ (RightModules B) :=
    L.mapIso (freeUnitIsoRegular A).symm ≪≫ e.app (𝟙_ C) ≪≫ freeUnitIsoRegular B
  obtain ⟨n,⟨t⟩⟩ := h
  exact ⟨n,⟨(e.app X).symm ≪≫ L.mapIso t ≪≫ L.mapBiproduct _ ≪≫
    biproduct.mapIso (fun _ => u)⟩⟩

end CatLib.RightModules
