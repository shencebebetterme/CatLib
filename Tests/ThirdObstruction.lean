/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:50:37 +08:00
-/
module

import CatLib.TensorCategory.Extension.Trivial
import CatLib.FusionCategory.Center.Linear
import CatLib.Models.FiniteVectorSpaces.Fusion

/-! # The third obstruction on the center and the trivial outer action on Vec -/

open CategoryTheory CatLib CatLib.BraidedAutEquivClass

universe u v
variable {k : Type u} [Field k]

/-- The tensor action on the actual Drinfeld center is detected by `O₃`. -/
example {C : Type u} [Category.{v} C] [FusionCategory k C] {G : Type (max u v)} [Group G]
    (ρ : G →* BraidedAutEquivClass k (Center C)) :
    obstruction₃ ρ = 0 ↔ Nonempty (Lift ρ) :=
  obstruction₃_eq_zero_iff_lift ρ

/-- Realize the trivial class action on finite-dimensional vector spaces. -/
example {G : Type (u+1)} [Group G] :
    Nonempty (Lift (1 : G →* BraidedAutEquivClass k (FGModuleCat.{u} k))) :=
  (obstruction₃_eq_zero_iff_lift _).mp (obstruction₃_one k G _)

/-- The lifted action retains the chosen tensor product on the identity functors. -/
example {G : Type*} [Group G] (g : G) (V : FGModuleCat.{u} k) :
    letI := (trivial_associative k G (FGModuleCat.{u} k)).action
    (CategoricalGroupAction.act (FGModuleCat.{u} k) g).obj V = V := rfl

#print axioms CatLib.BraidedAutEquivClass.obstruction₃_eq
#print axioms CatLib.BraidedAutEquivClass.obstruction₃_eq_zero_iff_lift
#print axioms CatLib.BraidedAutEquivClass.obstruction₃_one
