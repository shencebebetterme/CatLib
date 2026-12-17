/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:58:27 +08:00
-/
import CatLib.FusionCategory.Grading.PicardPentagon
import CatLib.TensorCategory.Extension.FourthObstruction

/-! # From actual triple comparison maps to the scalar fourth cocycle -/

open CategoryTheory CatLib
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P : PicardMultiplication k G B} {a : P.Reassociation}
    (ha : P.CompatibleReassociation a)

include ha in
example : ∃ ω, (P.homogeneousGrading a).HasDefect ω := ha.exists_defect

example : (P.homogeneousGrading a).HasDefect ha.defect := ha.hasDefect

noncomputable example : groupCohomology (trivialAssociatorCoefficients G kˣ) 4 :=
  ha.hasDefect.obstruction₄

include ha in
example (ω : G → G → G → G → kˣ) (h : (P.homogeneousGrading a).HasDefect ω) :
    ω = ha.defect := h.unique ha.hasDefect

#print axioms TensorReassociation.BalancedMove.loop_left
#print axioms TensorReassociation.BalancedMove.loop_balance₁
#print axioms TensorReassociation.BalancedMove.loop_balance₂
#print axioms TensorReassociation.BalancedMove.loop_balance₃
#print axioms PicardMultiplication.CompatibleReassociation.move
#print axioms PicardMultiplication.CompatibleReassociation.loop_scalar
#print axioms PicardMultiplication.CompatibleReassociation.exists_defect
#print axioms PicardMultiplication.CompatibleReassociation.hasDefect
