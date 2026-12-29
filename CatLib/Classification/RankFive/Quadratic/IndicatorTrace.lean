/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:42:19 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.Fourier
public import CatLib.FusionCategory.Indicators.ComplementBound
public import CatLib.Classification.RankFive.Quadratic.RationalRows
public import CatLib.Classification.RankFive.Quadratic.RationalPartner
public import CatLib.Classification.RankFive.Indicators

/-! # Indicator traces exclude both remaining quadratic profiles -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

open FusionCenter
variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep:ℂ))
local notation "x" => perronReciprocal C
local notation "y" => indicatorPerron p hs hp

local notation "v" => indicatorCoefficient p

variable {χ ψ ξ : GrothendieckRing C →+* ℂ}

include hs in
/-- A pair with odd product of codegrees and rational reciprocal
sum contributes that same rational number, even if the Galois
action interchanges the two codegrees. -/
theorem odd_pair (e : I ≃ R) {N : ℕ} (odd : Odd N)
    (norm : dualCodegree χ * dualCodegree ψ = N) {q : ℚ}
    (mass : (dualCodegree χ)⁻¹ + (dualCodegree ψ)⁻¹ = (q:ℂ)) :
    v χ + v ψ = (q:ℂ) := by
  obtain ⟨σ,h⟩ := odd_character_indicators p hs e
  have left : v χ = (σ (dualCodegree χ))⁻¹ :=
    h χ (ordinaryCodegree_isDNumber ψ).1 norm odd
  have right : v ψ = (σ (dualCodegree ψ))⁻¹ :=
    h ψ (ordinaryCodegree_isDNumber χ).1 ((mul_comm _ _).trans norm) odd
  rw [left,right,← map_inv₀,← map_inv₀,← map_add,mass,map_ratCast]

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}

theorem Triple.indicator_sum (T : S.Triple χ ψ ξ) :
    (y:ℂ) + (S.involution y:ℂ) + (v χ + v ψ + v ξ) = 1 := by
  have e := indicatorCoefficient_sum p ((row_card S.rank).trans S.rank.symm)
  have w : v S.other = (S.involution y:ℂ) := by
    rw [S.involution_apply,other,indicatorCoefficient_comp,indicatorCoefficient_perron p hs hp]
    rfl
  rw [T.full_sum,w,indicatorCoefficient_perron p hs hp] at e
  exact e

theorem Triple.indicator_lower (T : S.Triple χ ψ ξ)
    (four : dualCodegree ξ = 4) {q : ℚ} (odd : v χ + v ψ = (q:ℂ)) :
    1/2 - (q:ℝ) ≤ (y:ℂ).re + (S.involution y:ℂ).re := by
  have hx := integral_row_of_small S.rank S.perfect S.degree.ge ξ (n:=4)
    (by simpa using four) le_rfl
  have out : ξ ∉ rowOrbit d := by
    have c := S.mem_rest.mp (T.mem.mpr (Or.inr (Or.inr rfl)))
    simp [S.orbit_eq,c.1,c.2]
  have bound : (v ξ).re ≤ 1/2 := by
    rcases indicatorCoefficient_four p hs hp ξ out S.degree.ge four hx with e|e|e <;>
      rw [e] <;> norm_num
  have l := T.indicator_sum p hs hp
  rw [odd] at l
  have z := congrArg Complex.re l
  simp only [Complex.add_re,Complex.ratCast_re,Complex.one_re] at z
  linarith only [z,bound]

theorem Second.impossible (B : S.Second)
    (b : S.Bounds (y:ℂ).re (S.involution y:ℂ).re) : False := by
  obtain ⟨disc,norm,mass,f,pmass,div⟩ := B.survivor (b.second B) B.inert
  have odd : v B.χ + v B.ψ = ((1/3:ℚ):ℂ) := by
    apply odd_pair p hs (rowEquiv S.rank) (N:=45) (by decide)
    · rw [B.norm,norm]
    · rw [B.hi,B.lo]
      rw [ConjugatePair.mass,one_div,one_div,add_comm] at mass
      have mm := congrArg Complex.ofReal mass
      push_cast at mm ⊢
      exact mm
  have four : dualCodegree B.ξ = 4 := by rw [B.third,f]; norm_num
  have low := B.triple.indicator_lower p hs hp four odd
  push_cast at low

  have q : (y:ℂ).re ^ 2 * S.P.hi ≤ 5 := by rw [S.top]; exact b.small
  exact no_norm_forty_five S.ord pmass div q (by linarith only [low,b.joint disc])

theorem Triple.no_four_five_five (T : S.Triple χ ψ ξ)
    (four : dualCodegree χ = 4) (five : dualCodegree ψ = 5) (five' : dualCodegree ξ = 5)
    (disc : S.c = 5) (mass : S.P.mass = 7/20) (div : 400 ∣ S.P.norm)
    (b : S.Bounds (y:ℂ).re (S.involution y:ℂ).re) : False := by
  have odd : v ψ + v ξ = ((2/5:ℚ):ℂ) := by
    apply odd_pair p hs (rowEquiv S.rank) (N:=25) (by decide) <;> rw [five,five'] <;> norm_num
  have low := T.cycle.cycle.indicator_lower p hs hp four odd
  push_cast at low
  exact T.no_four_five four five disc mass div b.small (by linarith only [low,b.joint disc])

end Frame

end CatLib.RankFive.Quadratic
