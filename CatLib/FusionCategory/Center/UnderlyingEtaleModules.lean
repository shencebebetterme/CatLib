/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:23:01 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Module.FullCenterRestriction
public import CatLib.FusionCategory.LagrangianMorphisms
public import CatLib.TensorCategory.Module.SeparableFunctor

/-! # Modules over an underlying central algebra

For a connected étale algebra `L ∈ Z(C)`, the underlying algebra `U(L)`
is separable and nonzero. Hence its right modules form a nonzero
semisimple category, even if `U(L)` is no longer connected.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid FusionCategory.center

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] {L : Center C} [MonObj L]

/-- For L connected étale, the right U(L)-modules form a nonzero semisimple
module category. In particular the regular module contains a simple summand. -/
theorem IsConnectedEtaleAlgebraObject.underlying_modules (hL : IsConnectedEtaleAlgebraObject k L) :
    (∀ m : RightModules ((Center.forget C).obj L), IsFiniteSemisimple m) ∧
      Nonempty (SimpleClass (RightModules ((Center.forget C).obj L))) := by
  let U := Center.forget C
  have ss := RightModules.semisimple_of_fusion k (hL.1.2.map U L)
  let m := RightModules.regular (U.obj L)
  refine ⟨ss, (ss m).nonempty_simpleClass ?_⟩
  intro z
  apply hL.not_isZero
  apply IsZero.of_epi_eq_zero (𝟙 L)
  apply Center.ext
  exact congrArg (fun f : m ⟶ m => f.f) (z.eq_of_src (𝟙 m) 0)

namespace IsLagrangianAlgebra

/-- The module category of U(L) is nonzero semisimple for every Lagrangian L. -/
theorem underlying_modules (hL : IsLagrangianAlgebra k L) :
    (∀ m : RightModules ((Center.forget C).obj L), IsFiniteSemisimple m) ∧
      Nonempty (SimpleClass (RightModules ((Center.forget C).obj L))) :=
  hL.1.underlying_modules

/-- A fully faithful C-linear embedding C_A → C_{U(L)} exhibits L ≅ Z(A)
whenever Z(A) is Lagrangian. The map restricts the L-action to C_A. -/
def restrictIso [IsCommMonObj L] (hL : IsLagrangianAlgebra k L) {A : C} [MonObj A]
    (P : FullCenter A) (hP : IsLagrangianAlgebra k P.obj)
    (F : RightModules A ⥤ RightModules ((Center.forget C).obj L)) [F.LeftLinear C]
    [F.Full] [F.Faithful] : Mon.mk L ≅ Mon.mk P.obj := by
  let := hL.isIso hP (P.restrictHom L F)
  exact Mon.mkIso' (asIso (P.restrictHom L F))
end IsLagrangianAlgebra
end
end CatLib
