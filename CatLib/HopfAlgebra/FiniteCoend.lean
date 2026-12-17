/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:28:17 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendReconstruction
public import CatLib.CategoryTheory.Abelian.ExternalEnd
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-! # Finite-dimensional reconstruction

The representability result of EGNO 1.8.11 makes the coend finite dimensional
when the source is finite. In this case rationality is automatic and finite
comodules are exactly the finitely generated modules over the dual algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped ModuleCat

section
variable {k C A : Type*} [Field k] [AddCommGroup C] [Module k C] [Ring A] [Algebra k A]
  (e : A ≃ₗ[k] Module.Dual k C) [FiniteDimensional k C]

/-- For a finite-dimensional pairing space the two full subcategories agree. -/
theorem finiteRational.eq_isFG : finiteRational e = ModuleCat.isFG A := by
  funext M
  apply propext
  constructor
  · intro h
    have := h.1
    exact Module.Finite.of_restrictScalars_finite k A M
  · intro h
    have : Module.Finite A M := h
    have : FiniteDimensional k A := FiniteDimensional.of_injective e.toLinearMap e.injective
    have : FiniteDimensional k M := Module.Finite.trans A M
    exact finiteRational.of_finite e M

end

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [FiniteDimensional k C]

/-- For a finite coalgebra the equivalence to modules over the dual preserves
the underlying modules and all morphisms. -/
def FiniteRightComodule.dualEquivalence :
    FiniteRightComodule k C ≌ FGModuleCat (WithConv (C →ₗ[k] k)) where
  functor := ObjectProperty.ιOfLE (finiteRational.eq_isFG _).le
  inverse := ObjectProperty.ιOfLE (finiteRational.eq_isFG _).ge
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance FiniteRightComodule.dualEquivalence_linear :
    (FiniteRightComodule.dualEquivalence k C).functor.Linear k where
  map_smul _ _ := rfl

namespace MatrixCoefficient
universe u
variable {k : Type u} [Field k] {D : Type*} [Category* D] [Abelian D] [Linear k D]
  [FiniteAbelianCategory k D] (F : D ⥤ ModuleCat.{u} k) [F.Additive] [F.Linear k]
  [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- Corepresentability bounds the endomorphism space by one finite fiber. -/
theorem end_finiteDimensional : FiniteDimensional k (CategoryTheory.End F) := by
  obtain ⟨P, E, hE⟩ := FiniteLeftAdjoint.vectorFunctor_represented k F
  exact FiniteDimensional.of_injective _ (endEvaluation_bijective F E hE).injective

/-- The coalgebra in 1.10.1 is finite dimensional for a finite source. -/
theorem coend_finiteDimensional [HasCoend (bifunctor F)] : FiniteDimensional k (Coend F) := by
  have := end_finiteDimensional F
  apply (Module.finite_dual_iff k).mp
  exact FiniteDimensional.of_surjective (endEquivDual F).toLinearMap (endEquivDual F).surjective

variable [F.Faithful] [PreservesFiniteColimits F] [EssentiallySmall.{u} D]

/-- The finite case of reconstruction as left modules over the dual algebra. -/
def dualModuleEquivalence :
    letI := hasCoend F
    D ≌ FGModuleCat (WithConv (Coend F →ₗ[k] k)) := by
  let := hasCoend F
  have := coend_finiteDimensional F
  exact (equivalence F).trans (FiniteRightComodule.dualEquivalence k (Coend F))

end MatrixCoefficient
end CatLib
