/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:26:58 +08:00
-/
module

import CatLib.Classification.RankFive.InvolutionClassification

/-! # The weakly integral and quadratic branches in rank five -/

noncomputable section
open CatLib CatLib.RankFive CategoryTheory CatLib.FusionTable

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5)

include rank

example (wi : IsWeaklyIntegralFusion (C := C) ℂ) (ni : ¬ IsIntegralFusion (C := C) ℂ) :
    Relabels (categoryRule ℂ C) (table .su2Level4) ∨
    Relabels (categoryRule ℂ C) (table .lpr12) :=
  strict_weak_rule rank wi ni

example (pu : IsPseudoUnitary C) (two : Nat.card (Skeleton C)ˣ = 2)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) ∨
    Relabels (categoryRule ℂ C) (table .izumiEquivariantization) :=
  involution_irrational_rule rank pu two irr

#print axioms CatLib.RankFive.strict_weak_rule
#print axioms CatLib.RankFive.involution_irrational_rule
