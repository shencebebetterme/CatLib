/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:13:07 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Ordinary
public import CatLib.Classification.RankFive.PerfectQuartic.FourierTrace
public import CatLib.Classification.RankFive.PerfectQuartic.Indicator

/-! # Fourier bounds for an actual quartic dimension field

Apply the common Galois quotient at the level of the spherical
center to both the ordinary and the indicator estimates.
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

local notation "X" => perronReciprocal C
set_option quotPrecheck false
local notation "Xr" => (fun g : dimensionField C ≃ₐ[ℚ] dimensionField C =>
  (g (perronReciprocal C) : ℂ).re)

namespace RationalRow
variable (r : RationalRow C)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

local notation "Y" => indicatorPerron p hs hp
local notation "Q" => ∑ g : dimensionField C ≃ₐ[ℚ] dimensionField C,
  (g (indicatorPerron p hs hp) : ℂ).re

open QuarticTrace QuarticFourier
open scoped IsMulCommutative
attribute [local instance] centerRigid

theorem fourier_bounds {cyclic : Bool} (w : Fin 4 ≃ G) (base : w 0 = 1)
    (law : ∀ i j, w (quarticMul cyclic i j) = w i * w j) :
    let q := Xr ∘ w
    (∀ i, i ≠ 0 → 5 * coeff q i ^ 2 ≤ 1) ∧
    (cyclic = true → 15 * (coeff q 1 ^ 2 + coeff q 3 ^ 2) ≤ 2) ∧
    2*(1-(r.f:ℝ)⁻¹) + Q ≤ 11/5 + 12*q 0 + 8*Real.sqrt (q 0) := by
  intro q
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let rib := ribbonCenterOfSpherical ℂ p hs
  let : NeZero (ribbonTwistLevel rib) := ⟨(ribbonTwistLevel_pos rib).ne'⟩
  let M := centerCongruenceMatrices p hs rib (centerBraidingTwist_induced p)
  obtain ⟨π, onto, even, lift⟩ := exists_pivotal_quotient p hs M
  obtain ⟨all, cyclic⟩ := ordinary_bounds π onto even w base q
    (fun η => by
      simp only [q, Function.comp_apply, perronReciprocal_real]
      rw [w.sum_comp (fun g => (η g : ℂ)*(g X : ℂ))]
      exact perron_norm_sq_le p hs hp π lift η) law
  refine ⟨all, cyclic, ?_⟩
  have main := trace_upper r.card π onto even (fun g => (g X : ℂ)) (fun g => (g Y : ℂ))
    (indicatorPerron_sharp_norm_le p hs hp r.rank)
    (fun η => perron_joint_bound p hs hp π lift η 2 1)
  rw [r.sum_mass] at main
  change 2*(1-(r.f:ℝ)⁻¹) + Q ≤
    11/5 + 12*Xr (w 0) + 8*Real.sqrt (Xr (w 0))
  rw [base]
  exact main

end RationalRow
end PerfectQuartic
end CatLib.RankFive
