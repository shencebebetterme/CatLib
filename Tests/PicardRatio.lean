/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:06:58 +08:00
-/
import CatLib.FusionCategory.Grading.PicardRatio

/-! # Independence from the balanced reassociation -/

open CatLib
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [CategoryTheory.Category.{u} B]
    [FusionCategory k B] {P : PicardMultiplication k G B} {a b : P.Reassociation}
    (ha : P.CompatibleReassociation a) (hb : P.CompatibleReassociation b)

example : ∃ s : G → G → G → kˣ, ∀ X Y Z,
    (P.comparisons b).reassociation.α X Y Z =
      ((P.homogeneousGrading a).rescale s).α X Y Z := ha.exists_rescale hb

example {ω η : G → G → G → G → kˣ}
    (d : (P.homogeneousGrading a).HasDefect ω)
    (e : (P.homogeneousGrading b).HasDefect η) : e.obstruction₄ = d.obstruction₄ :=
  ha.class_eq hb d e

#print axioms BalancedBifunctor.IsReassociation.exists_smul
#print axioms PicardMultiplication.CompatibleReassociation.exists_ratio
#print axioms PicardMultiplication.CompatibleReassociation.exists_rescale
#print axioms PicardMultiplication.CompatibleReassociation.class_eq
