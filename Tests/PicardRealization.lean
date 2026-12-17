/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:00:37 +08:00
-/
import CatLib.FusionCategory.Grading.PicardRealization

/-! # Recovering an extension solely from the corrected multiplication -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
open scoped Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} {a : P.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction)

example : FusionCategory k (h.system j).Total := inferInstance
example : (h.system j).grading.IsFaithful := (h.system j).faithful
example : (h.marking j).functor.Monoidal := inferInstance
example : (h.marking j).functor.Linear k := inferInstance

example (g : G) : (P.piece g).carrier ≌ (h.system j).grading.Component g := h.component j g

example (g l : G) :
    (P.product g l).tensor.obj.toFunctor ⋙ h.inclusion j (g*l) ≅
      ((h.inclusion j g).prod (h.inclusion j l)) ⋙ tensor (h.system j).Total :=
  h.multiplicationIso j g l

example {ω : G → G → G → G → kˣ} (d : (P.homogeneousGrading a).HasDefect ω) :
    d.obstruction₄ = 0 ↔ ∃ s, Nonempty ((P.homogeneousGrading a).FusionRealization s) :=
  h.obstruction₄_eq_zero_iff_realizable d

open PicardMultiplication.CompatibleReassociation
#print axioms system
#print axioms marking
#print axioms component
#print axioms multiplicationIso
#print axioms realization
#print axioms realizable_iff
#print axioms obstruction₄_eq_zero_iff_realizable
