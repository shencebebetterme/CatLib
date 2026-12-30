/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:16:56 +08:00
-/
import CatLib.FusionCategory.Center.NondegenerateFusion
import CatLib.FusionCategory.MugerRank
import CatLib.FusionCategory.Dimension.CentralizerFormula
import CatLib.FusionCategory.Pointed.IntrinsicDimension
import CatLib.Modular.MugerCriterion

/-! # Center and centralizer results in arbitrary characteristic -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section
attribute [local instance] FusionCenter.centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]

example : IsFusionCategory k (Center C) ↔ TensorCategory.globalDim k C ≠ 0 :=
  fusionCategory_center_iff k C

example (h : TensorCategory.globalDim k C = 0) : ¬ IsFusionCategory k (Center C) :=
  fun ss => (fusionCategory_center_iff k C).mp ss h

end

section
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [BraidedFusionCategory k C] (S : ClosedSimpleClasses k C)

example (h : IsMugerNondegenerate C) : IsFusionCategory k (Center C) :=
  fusionCategory_center_of_nondegenerate k h

example (h : IsMugerNondegenerate C) : TensorCategory.globalDim k C ≠ 0 :=
  FusionCategory.intrinsicDim_ne_zero_of_nondegenerate k h

example (r : RibbonStructure C) : r.IsModular k ↔ IsMugerNondegenerate C :=
  r.isModular_iff_isMugerNondegenerate_over k

example : S.centralizer.centralizer = S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer :=
  S.doubleCentralizer

example (nd : IsMugerNondegenerate S.Category) :
    Nat.card (SimpleClass S.Category) * Nat.card (SimpleClass S.centralizer.Category) =
      Nat.card (SimpleClass C) :=
  S.rank_mul_centralizer_of_nondegenerate nd

example (nd : IsMugerNondegenerate S.Category) (hp : Nat.Prime (Nat.card (SimpleClass C))) :
    S = ClosedSimpleClasses.trivial k ∨ S = ⊤ :=
  S.eq_trivial_or_top_of_prime_rank nd hp

variable [Fintype (SimpleClass C)]

example : S.fpDim * S.centralizer.fpDim = fusionGlobalFPDim (C := C) k *
    (S ⊓ (⊤ : ClosedSimpleClasses k C).centralizer).fpDim :=
  S.fpDim_mul_centralizer

example (nd : IsMugerNondegenerate C) :
    S.fpDim * S.centralizer.fpDim = fusionGlobalFPDim (C := C) k :=
  S.fpDim_mul_centralizer_of_ambient_nondegenerate nd

example (nd : IsMugerNondegenerate S.Category) :
    S.fpDim * S.centralizer.fpDim = fusionGlobalFPDim (C := C) k :=
  S.fpDim_mul_centralizer_of_nondegenerate nd

example (nd : IsMugerNondegenerate (invertibles k C).Category) :
    (Nat.card (Skeleton C)ˣ : k) ≠ 0 :=
  card_units_ne_zero_of_nondegenerate k nd

end

#print axioms fusionCategory_center_iff
#print axioms FusionCategory.intrinsicDim_ne_zero_of_nondegenerate
#print axioms RibbonStructure.isModular_iff_isMugerNondegenerate_over
#print axioms ClosedSimpleClasses.doubleCentralizer
#print axioms ClosedSimpleClasses.fpDim_mul_centralizer
#print axioms ClosedSimpleClasses.pointed_factor_dimensions
