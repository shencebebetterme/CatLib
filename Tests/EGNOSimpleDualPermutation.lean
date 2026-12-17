/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:13:25 +08:00
-/
import CatLib.TensorCategory.SimpleDualPermutation

/-! # One-sided duals and simple classes (EGNO 4.2.11) -/

noncomputable section
open CategoryTheory CatLib CatLib.GrothendieckRing

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
    [RingCategory k C] [Fintype (SimpleClass C)]

example (X : C) :
    (compositionPositiveBasis k).fpDim (of (Xᘁ : C)) =
      (compositionPositiveBasis k).fpDim (of X) :=
  fpDim_dual k X

example (i : SimpleClass C) : Simple (i.repᘁ : C) :=
  simple_dual_rep k i

example (d : ℝ) (i : {i : SimpleClass C // simpleFPDim k i = d}) :
    (simpleDualPermutation k d i).val =
      @SimpleClass.of _ _ _ (i.val.repᘁ) (simple_dual_rep k i.val) :=
  simpleDualPermutation_apply k d i

#print axioms GrothendieckRing.dualHom
#print axioms GrothendieckRing.fpDim_dual
#print axioms GrothendieckRing.simple_dual_rep
#print axioms GrothendieckRing.simpleDualPermutation
#print axioms GrothendieckRing.simpleDualPermutation_apply
