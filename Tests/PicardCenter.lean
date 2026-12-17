/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:15:25 +08:00
-/
import CatLib.FusionCategory.Grading.PicardCenter

/-! # The center action of a prescribed Brauer–Picard multiplication -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    [IsAlgClosed k] [CharZero k] (P : PicardMultiplication k G B)

example (g : G) : P.centerHom g = (P.classOf g).centerAction := rfl

example : P.obstruction₃ = 0 ↔ ∃ m : P.centerRepresentatives.Comparisons, m.Associative :=
  P.obstruction₃_eq_zero_iff

attribute [local instance] FusionGrading.neutralFusionCategory
example [Fintype (SimpleClass B)] (δ : FusionGrading k B G) (hf : δ.IsFaithful) :
    G →* BraidedAutEquivClass k (Center (δ.Component 1)) :=
  δ.componentCenterAction hf

#print axioms PicardMultiplication.classOf_multiplicative
#print axioms PicardMultiplication.centerHom
#print axioms PicardMultiplication.obstruction₃_eq_zero_iff
#print axioms FusionGrading.componentCenterAction
