/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.Pivotal.RadfordTrace
public import CatLib.Classification.RankTwo.Pivotal.RadfordDimension
public import CatLib.TensorCategory.Pivotal.PairedTrace

/-! # Rank-two fourth duality and spherical descent (Ostrik, Proposition 2.1)

The square of the canonical simple self-dual components is monoidal. Its
normalized lifts therefore satisfy the signed fusion rules with a positive
unit channel, reducing sphericity to the ENO global-dimension divisibility.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankTwo

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

/-- The Radford fourth-dual isomorphism of a rank-two complex fusion category
obtained by squaring its canonical simple self-dual components. -/
theorem rankTwoFourthDual_monoidal : FourthDualTensorCompatible (rankTwoFourthDual h) :=
  rankTwoFourthDual_monoidal_of_balanced_tensor h fun i j f =>
    FusionCenter.tensorLift_trace_balanced (X := i.rep) (Y := j.rep) ℂ
      (rankTwoLift h i.rep).1 (rankTwoLift h j.rep).1
      (rankTwoLift_trace_balanced h i.rep) (rankTwoLift_trace_balanced h j.rep) f

include h in
/-- The dimension of the canonical lift of the nonunit simple satisfies the
signed fusion equation before any ENO integrality assumption. -/
theorem selfDualLift_signed_dimension (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ)
    (e : x.rep ≅ x.repᘁ) :
    ∃ m : ℤ, (FusionCenter.quantumDimension ℂ (FusionCenter.selfDualLift e).hom)^2 =
      1 + (m : ℂ) * FusionCenter.quantumDimension ℂ (FusionCenter.selfDualLift e).hom := by
  let s (i : SimpleClass C) := rankTwoLift h i.rep
  let hδ := rankTwoFourthDual_monoidal h
  obtain ⟨a, ha, hc⟩ := rankTwoLift_positive_cup h x.rep e
  have hu := unitChannelsPositive_of_duality_channel hδ s h x hx (rankTwoLift_unit_dimension h) a ha hc
  let T := channelOperator (s x) ((s x).tensor hδ (s x))
  let P := Module.finrank ℂ (T.eigenspace 1)
  let N := Module.finrank ℂ (T.eigenspace (-1))
  have hd := nonunit_quantumDimension_square hδ s hu h x hx
  change (FusionCenter.quantumDimension ℂ (s x).1.hom) ^ 2 =
    1 + ((P : ℂ) - (N : ℂ)) * FusionCenter.quantumDimension ℂ (s x).1.hom at hd
  rw [show (s x).1.hom = _ from rankTwoSelfDualExtension_simple h x.rep e] at hd
  exact ⟨(P : ℤ) - (N : ℤ), by simpa only [Int.cast_sub, Int.cast_natCast] using hd⟩


include h in
/-- Rank-two spherical descent assuming the ENO divisibility theorem for the
categorical and Frobenius–Perron dimensions of the given category. -/
theorem spherical_of_category_dimension_ratio
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hq : IsIntegral ℤ (categoricalDimOfIso ℂ s / (fusionGlobalFPDim (C := C) ℂ : ℂ))) :
    AdmitsSphericalStructure C :=
  spherical_of_fourthDual_and_category_ratio h (rankTwoFourthDual_monoidal h) s hq

end CatLib.RankTwo
