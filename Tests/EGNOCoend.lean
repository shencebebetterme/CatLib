/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:10:31 +08:00
-/
import CatLib.HopfAlgebra.CoendComparison

/-! EGNO 1.10.1. The small case needs no coend or coalgebra hypothesis. -/

open CategoryTheory CategoryTheory.Limits CatLib CatLib.MatrixCoefficient

universe u

variable {k : Type u} [Field k] {C : Type u} [SmallCategory C]
  (F : C ⥤ ModuleCat.{u} k) [∀ X, FiniteDimensional k (F.obj X)]

example : HasCoend (bifunctor F) := by infer_instance
noncomputable example : Coalgebra k (Coend F) := by infer_instance
example [F.Faithful] : (comparison F).Faithful := by infer_instance
example [Abelian C] [F.Additive] : IsDominant (comparison F) := comparison_dominant F

#print axioms LocallyFinite.of_faithful_exact
#print axioms MatrixCoefficient.relation
#print axioms MatrixCoefficient.endEquivDual
#print axioms MatrixCoefficient.coalgebra
#print axioms MatrixCoefficient.coaction
#print axioms MatrixCoefficient.coact_natural
#print axioms MatrixCoefficient.comparison
#print axioms MatrixCoefficient.comparison_dominant
