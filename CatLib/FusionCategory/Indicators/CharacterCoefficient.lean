/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:26 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PerronWeight
public import CatLib.FusionCategory.Codegree.CharacterRank
public import CatLib.FusionCategory.Frobenius.FPCodegree

/-! # Character expansion of the second indicator vector

The coefficient at a character is the indicator evaluation divided by
the formal codegree. It commutes with conjugation and, for a positive
pivot, specializes to the normalized Perron weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CharacterProjector Codegree FusionCenter GrothendieckRing
open Frobenius.Tower.OrbitDegree
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℂ)
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C:=C) ℂ))

/-- Normalized second indicator evaluated at a ring character. -/
def indicatorCoefficient : ℂ :=
  (∑ i : I, secondIndicator p i.rep * χ (of i.rep)) / dualCodegree χ

theorem indicatorCoefficient_comp (σ : ℂ →+* ℂ) :
    indicatorCoefficient p (σ.comp χ) = σ (indicatorCoefficient p χ) := by
  have fix (i : I) : σ (secondIndicator p i.rep) = secondIndicator p i.rep := by
    rcases secondIndicator_simple p i.rep with h|h|h <;> simp [h]
  simp only [indicatorCoefficient,dualCodegree_comp,RingHom.comp_apply,map_div₀,
    map_sum,map_mul,fix]

theorem indicatorCoefficient_sum [Fintype (GrothendieckRing C →+* ℂ)]
    (full : Fintype.card R = Fintype.card I) :
    ∑ ρ : R, indicatorCoefficient p ρ = 1 := by
  have col := full_unit_column (id : R → R) Function.injective_id full
  simp only [id_eq] at col
  simp only [indicatorCoefficient,Finset.sum_div,mul_div_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,col]
  simp [secondIndicator_iso p (fusionUnitClassRepIso ℂ),secondIndicator_unit]

theorem indicatorCoefficient_perron (hs : p.IsSpherical)
    (hp : ∀ i : I, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep:ℂ)) :
    indicatorCoefficient p d = (indicatorPerron p hs hp:ℂ) := by
  rw [indicatorCoefficient,fp_codegree,indicatorPerron_val]
  simp only [RingHom.comp_apply,fusionFPCharacter_of]
  rfl

end CatLib.IntrinsicSphericalization
