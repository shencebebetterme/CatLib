/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:31:18 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuintic.Fourier
public import CatLib.Classification.RankFive.PerfectQuintic.CyclotomicBasis
public import CatLib.Classification.RankFive.PerfectDimensions
public import CatLib.Classification.RankFive.PerfectIntegrality
public import CatLib.FusionCategory.Indicators.PerronFourier
import CatLib.NumberTheory.IndicatorCyclotomicField
import CatLib.NumberTheory.QuadraticCyclotomicCharacter

/-! # The perfect quintic case in rank five

Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§14.2, Proposition 14.2 (pp. 28–29). The conductor is detected by
Parseval using the lower bound 25 in the absence of a small generating
simple. The trace pairing then produces such a simple directly.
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

namespace PerfectQuintic
open FusionCenter
variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 5)

attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "σ" => dimensionFieldLift C
local notation "X" => perronReciprocal C
set_option quotPrecheck false
local notation "Xr" => (fun g : dimensionField C ≃ₐ[ℚ] dimensionField C =>
  (g (perronReciprocal C) : ℂ).re)

open scoped IntermediateField IsMulCommutative
include rank irr deg

theorem moment_and_field (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (small : Xr 1 < 1 / 25) :
    (∑ g : G, Xr g ^ 2) ≤ 3 / 11 ∧
      ∃ ζ : ℂ, IsPrimitiveRoot ζ 11 ∧ K ≤ ℚ⟮ζ⟯ := by
  obtain ⟨N, z, pos, hz, le⟩ := dimensionField_cyclotomic C
  let : NeZero N := ⟨pos.ne'⟩
  have hz' := stdAddChar_one_primitive N
  rw [← indicatorValueField_eq_adjoin_root hz, indicatorValueField_eq_adjoin_root hz'] at le
  obtain ⟨π, onto, -, lift⟩ := cyclotomic_restriction_to_real_field hz' K le
    (fun x => dimensionField_conjugates_real C x 1)
  have c : Fintype.card G = 5 := (dimensionField_card C).trans deg
  obtain ⟨m, div, ker⟩ := quintic_conductor Xr c (mass rank irr deg) π onto
    (fun η _ => by
      simp only [perronReciprocal_real]
      exact perron_norm_sq_le p hs hp π lift η) small
  exact ⟨m, cyclotomic_level_of_kernel div hz' K π lift (ker div)⟩

end PerfectQuintic

open PerfectQuintic FusionTable

/-- A perfect pseudo-unitary rank-five category of quintic degree has
the adjoint SU(2) level-nine fusion rule. -/
theorem perfect_quintic (rank : Fintype.card (SimpleClass C) = 5)
    (pu : IsPseudoUnitary C) (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : Module.finrank ℚ (dimensionField C) = 5) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level9) := by
  suffices ∃ j : I, j ≠ o ∧ fusionFPDim ℂ j.rep ≤ 2 by
    obtain ⟨j, ne, bound⟩ := this
    exact (perfect_small rank perfect (by omega) j ne bound).1
  by_contra! large
  have irr := perfect_not_weaklyIntegral rank perfect (by omega)
  have small := small_reciprocal rank irr deg large
  obtain ⟨p, hs, hp⟩ := pu.existsUnique_positivePivot.exists
  obtain ⟨m, ζ, h, inc⟩ := moment_and_field rank irr deg p hs hp small
  obtain ⟨n, odd, lt, norm⟩ := small_norm rank irr deg p hs hp small m
  obtain ⟨j, ne, bound⟩ := nontrivial_short rank irr deg h inc pu odd lt norm
  exact (large j ne).not_ge bound

end CatLib.RankFive
