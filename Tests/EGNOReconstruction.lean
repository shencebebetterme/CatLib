/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:21:42 +08:00
-/
import CatLib.HopfAlgebra.CoendReconstruction

/-! EGNO 1.10.1 with no assumed coend, projective generators or local finiteness. -/

open CategoryTheory Limits CatLib MatrixCoefficient
open scoped ModuleCat
noncomputable section

universe u v w

variable {k : Type u} [Field k] {C : Type w} [Category.{v} C] [Abelian C] [Linear k C]
  [EssentiallySmall.{u} C] (F : C ⥤ ModuleCat.{u} k) [F.Additive] [F.Linear k]
  [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [∀ X, FiniteDimensional k (F.obj X)]

example : LocallyFinite k C := (reconstruction F).1

example :
    letI := MatrixCoefficient.hasCoend F
    C ≌ FiniteRightComodule k (Coend F) := equivalence F

example :
    letI := MatrixCoefficient.hasCoend F
    (comparison F).Linear k ∧ (comparison F).IsEquivalence := by
  let := MatrixCoefficient.hasCoend F
  exact ⟨inferInstance, (reconstruction F).2⟩

#print axioms MatrixCoefficient.pointedCowedgeIsColimit
#print axioms MatrixCoefficient.hasCoend
#print axioms MatrixCoefficient.coeff_eq_zero_iff
#print axioms MatrixCoefficient.image_of_invariant_point
#print axioms MatrixCoefficient.image_of_invariant
#print axioms MatrixCoefficient.comparison_liftsSubobjects
#print axioms MatrixCoefficient.comparison_linear
#print axioms MatrixCoefficient.comparison_isEquivalence
#print axioms MatrixCoefficient.reconstruction
#print axioms MatrixCoefficient.equivalence
