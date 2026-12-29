/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:55:52 +08:00
-/
module

public import CatLib.Classification.RankFive.PerronOrbit
public import CatLib.Classification.RankFive.Characters
public import CatLib.NumberTheory.CharacterOrder

/-! # Residues in the Perron dimension ring

For the quartic orbit the rational character descends to the dimension
ring modulo its codegree. The trace against the unit column determines
the residue of a simple codegree quotient. Its inverses also belong to
the same ring when they are algebraic integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

namespace PerfectQuartic
open FusionCenter
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "σ" => dimensionFieldLift C

/-- The rational character alongside a four-element Perron orbit. -/
structure RationalRow (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] where
  rank : Fintype.card (SimpleClass C) = 5
  irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ
  deg : Module.finrank ℚ (dimensionField C) = 4
  χ : GrothendieckRing C →+* ℂ
  fixed : ∀ τ : ℂ ≃ₐ[ℚ] ℂ, τ.toRingHom.comp χ = χ
  f : ℕ
  four : 4 ≤ f
  codegree : dualCodegree χ = (f : ℂ)

namespace RationalRow
variable (r : RationalRow C)

theorem fpos : 0 < r.f := lt_of_lt_of_le (by decide) r.four

include r in
theorem card : Fintype.card G = 4 := (dimensionField_card C).trans r.deg

theorem mass : (∑ g : G, (σ g D)⁻¹) = 1 - (r.f : ℂ)⁻¹ := by
  rw [← r.codegree]
  exact quartic_mass r.rank r.irr r.deg σ (dimensionFieldLift_apply C) r.χ r.fixed

theorem integral (x : GrothendieckRing C) : ∃ k : ℤ, (k : ℂ) = r.χ x :=
  integer_of_fixed_complex (grothendieck_character_isIntegral r.χ x)
    (fun τ => DFunLike.congr_fun (r.fixed τ) x)

/-- The trace of the Perron value against the reciprocal codegrees,
modulo integers, is the negative rational-row contribution. -/
theorem unit_trace (x : GrothendieckRing C) :
    ∃ k : ℤ, (∑ g : G, σ g (d x) / σ g D) + r.χ x / r.f = k := by
  rw [← (simpleBasis ℂ).sum_repr x]
  refine ⟨∑ i : I, (simpleBasis ℂ).repr x i * (if i = o then 1 else 0), ?_⟩
  simp only [map_sum, Complex.ofRealHom_eq_coe, simpleBasis_apply, RingHom.comp_apply,
    fusionFPCharacter_of, sum_div, zsmul_eq_mul, map_mul, map_intCast]
  rw [sum_comm, ← sum_add_distrib, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  have col := quartic_unit_column r.rank r.irr r.deg σ (dimensionFieldLift_apply C)
    r.χ r.fixed i
  rw [r.codegree] at col
  simp only [Int.cast_mul, apply_ite ((↑) : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  simpa only [mul_add, mul_sum, ← mul_div_assoc] using
    congrArg ((↑((simpleBasis ℂ).repr x i) : ℂ) * ·) col

/-- The joint order of the Perron and rational characters. -/
def order : CharacterOrder (GrothendieckRing C) where
  value := d
  rational := r.χ
  modulus := r.f
  positive := r.fpos
  algebraic := grothendieck_character_isIntegral _
  integer := r.integral
  weight := fun z => ∑ g : G, σ g z / σ g D
  unit_column := r.unit_trace

end RationalRow
end PerfectQuartic
end CatLib.RankFive
