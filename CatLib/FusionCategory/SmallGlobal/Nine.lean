/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:51:51 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicRank
public import CatLib.FusionCategory.SmallGlobal.TwicePrime
public import CatLib.FusionCategory.Core.Nondegenerate
public import CatLib.FusionCategory.Grading.PrimeSquare

/-! # The rank-six alternative in dimension nine -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (9:ℂ))
include hs dim

/-- The reduction in Yu, Theorem 4.8. In the nonpointed case all
nontrivial simples have irrational Perron dimension. -/
theorem nine :
    IsPointedTensorCategory (C := C) ∨
    (¬ IsWeaklyIntegralFusion (C := C) ℂ ∧ IsMugerNondegenerate C ∧
      Fintype.card (SimpleClass C) = 6 ∧ (∀ i : L, fusionDualClass ℂ i = i) ∧
      integralClasses ℂ C = ClosedSimpleClasses.trivial ℂ) := by
  by_cases w : IsWeaklyIntegralFusion (C := C) ℂ
  · left
    apply FusionGrading.pointed_of_odd_prime_square Nat.prime_three _ (by decide)
    apply Complex.ofReal_injective
    rw [weak_eq P hs w,dim]
    norm_num
  obtain ⟨rank,sd,only⟩ := nine_rank P hs dim w
  have eq : integralClasses ℂ C = ClosedSimpleClasses.trivial ℂ :=
    le_antisymm (fun i hi => only i hi) (trivial_le _)
  refine .inr ⟨w,?_,rank,sd,eq⟩
  apply (isMugerNondegenerate_iff ℂ).mpr
  intro i h
  let Z := (⊤ : ClosedSimpleClasses ℂ C).centralizer
  have inc := Z.symmetric_le_integral (centralizer_antitone le_top)
  rw [eq] at inc
  apply inc
  apply (Z.simple_rep i).mp
  unfold Z
  rw [centralizer,centralizerClasses_property,property_top]
  exact (transparent_iff_simple ℂ _).mpr h

end CatLib.SmallGlobal
