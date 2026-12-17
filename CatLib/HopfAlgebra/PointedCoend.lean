/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:27:12 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendReconstruction
public import CatLib.HopfAlgebra.PointedDual
public import Mathlib.Algebra.Category.ModuleCat.Simple

/-! # A pointed reconstruction coalgebra (EGNO 1.9.15)

The coend comparison preserves the dimensions of fibers. Under the
reconstruction equivalence, each nonzero comodule with no proper nonzero
stable subspace therefore comes from a simple object with the same dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits WithConv finiteRational
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} [Field k]

namespace RightCoaction

variable {A : Type v} [AddCommGroup A] [Module k A] [Coalgebra k A]
    {V : Type (max u v)} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : RightCoaction k A V)
local notation "D" => WithConv (A →ₗ[k] k)

/-- A simple coaction gives a simple object of the rational module category. -/
theorem simple_toFiniteRightComodule [Nontrivial V]
    (hs : ∀ W : Submodule k V, ρ.IsStable k W → W = ⊥ ∨ W = ⊤) :
    Simple ρ.toFiniteRightComodule := by
  let := ρ.dualModule
  have simple : IsSimpleModule D V := ρ.isSimpleModule_of_stable hs
  let P := finiteRational (WithConv.linearEquiv k (A →ₗ[k] k))
  have : Simple (P.ι.obj ρ.toFiniteRightComodule) :=
    (simple_iff_isSimpleModule' _).mpr simple
  exact P.ι.simple_of_simple_obj _

/-- Bundling the coaction does not change the underlying dimension. -/
theorem finrank_toFiniteRightComodule :
    Module.finrank k ρ.toFiniteRightComodule.obj = Module.finrank k V := by
  let := ρ.dualModule
  have := ρ.dualModule_tower
  let e : ρ.toFiniteRightComodule.obj ≃ₗ[D] V := LinearEquiv.refl _ _
  exact (e.restrictScalars k).finrank_eq

end RightCoaction

namespace MatrixCoefficient

variable {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
    [∀ X, FiniteDimensional k (F.obj X)]

/-- The fiber functor and its lift to rational modules have the same dimension. -/
theorem finrank_comparison [HasCoend (bifunctor F)] (X : C) :
    Module.finrank k ((comparison F).obj X).obj = Module.finrank k (F.obj X) :=
  (coaction F X).finrank_toFiniteRightComodule

variable [Abelian C] [Linear k C] [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [EssentiallySmall.{u} C]

/-- The pointedness step of EGNO 1.9.15, given a faithful exact fiber
functor taking simple objects to one-dimensional spaces. -/
theorem isPointedCoalgebra_of_finrank_simple
    (h : ∀ (X : C) [Simple X], Module.finrank k (F.obj X) = 1) :
    letI := hasCoend F
    IsPointedCoalgebra k (Coend F) := by
  let := hasCoend F
  intro n ρ hn hs
  have : NeZero n := ⟨hn⟩
  let E := equivalence F
  let Y := ρ.toFiniteRightComodule
  have : Simple Y := ρ.simple_toFiniteRightComodule hs
  have := simple_obj E.inverse Y
  let P := finiteRational (WithConv.linearEquiv k (Coend F →ₗ[k] k))
  let i : ((comparison F).obj (E.inverse.obj Y)).obj ≃ₗ[WithConv (Coend F →ₗ[k] k)] Y.obj :=
    (P.ι.mapIso (E.counitIso.app Y)).toLinearEquiv
  have dim := (i.restrictScalars k).finrank_eq
  rw [finrank_comparison, h] at dim
  have hy := ρ.finrank_toFiniteRightComodule
  rw [Module.finrank_pi, Fintype.card_fin] at hy
  exact hy.symm.trans dim.symm

end MatrixCoefficient
end CatLib
