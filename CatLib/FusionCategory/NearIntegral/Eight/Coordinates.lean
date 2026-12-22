/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:43:27 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Characters
public import CatLib.FusionCategory.Center.AverageCoefficient
public import CatLib.FusionCategory.NearIntegral.PointedCommutativity

/-! # Two coordinate identities for the ordinary labels -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)

local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C:=C)
local notation "S" => inducedUnitSupport (C:=C)

namespace Eight
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1

namespace Pattern
variable {p} (P : Pattern (ρ:=ρ) p)

open scoped ComplexConjugate

omit [Fintype (SimpleClass (Center C))] in
theorem dual_val (φ : K →+* ℂ) (l : I) :
    φ (of (fusionDualClass ℂ l).rep) = conj (φ (of l.rep)) := by
  let := simple_rightDual ℂ l.rep
  rw [← character_dual_eq_conjugate]
  exact congrArg φ (of_iso (SimpleClass.repOfIso (l.repᘁ : C)))

theorem formula (hs : p.IsSpherical) (a : K) (d α : ℂ)
    (ev : ∀ f : P.i.rep ⟶ U, transferRepresentation p P.i.rep a f = α • f)
    (val : (N : ℂ) * (D P.pair.a * P.pair.φ a + D P.pair.b * P.pair.ψ a) = G * d)
    (l : I) (hl : l ≠ ρ) :
    (N : ℂ) * (↑((simpleBasis ℂ).repr a l) - α * ((simpleBasis ℂ).repr 1 l : ℂ)) =
      (d - α) * (n l : ℂ) +
      P.b * (P.χ a - α) * conj (P.χ (of l.rep)) +
      P.c * (P.ξ a - α) * conj (P.ξ (of l.rep)) := by
  have e := residual_sum p hs a α l
  obtain ⟨f,g⟩ := P.pair.agree l hl
  rw [P.support,residual_zero p a α l P.i ev,P.row.residual,P.col.residual,
    P.pair.left.residual,P.pair.right.residual,dual_val P.χ,dual_val P.ξ,
    dual_val P.pair.φ,dual_val P.pair.ψ,f,g,map_intCast] at e
  apply mul_right_cancel₀ (sphericalGlobalDimension_ne_zero p hs)
  linear_combination (N : ℂ) * e + (n l : ℂ) * val - α * (n l : ℂ) * P.pair.total +
    (P.χ a - α) * conj (P.χ (of l.rep)) * P.bj +
    (P.ξ a - α) * conj (P.ξ (of l.rep)) * P.ck

theorem average (hs : p.IsSpherical) (l : I) (hl : l ≠ ρ)
    (nu : (simpleBasis ℂ).repr (1 : K) l = 0) :
    (P.t : ℂ) * ((simpleBasis ℂ).repr V l : ℂ) =
      P.t * (2 * (n l : ℂ) + conj (P.χ (of l.rep)) + conj (P.ξ (of l.rep))) -
      2 * ((n l : ℂ) + P.b * conj (P.χ (of l.rep)) + P.c * conj (P.ξ (of l.rep))) := by
  have tp : (P.t : ℂ) ≠ 0 := by exact_mod_cast P.tp.ne'
  let α := 2 * (N : ℂ) / P.t
  have t : (P.t : ℂ) * α = 2 * (N : ℂ) := by unfold α; field_simp
  have ev (f : P.i.rep ⟶ U) : transferRepresentation p P.i.rep V f = α • f := by
    have w := transfer_average p hs (ribbonCenterOfSpherical ℂ p hs) (centerBraidingTwist_induced p) P.i f
    rw [P.two,Nat.cast_ofNat] at w
    apply smul_right_injective _ (mul_ne_zero tp (sphericalGlobalDimension_ne_zero p hs))
    dsimp only
    rw [← P.ti,mul_smul,w,← mul_smul,← mul_smul]
    congr 1
    linear_combination -G * t - α * P.ti
  have e := P.formula hs V (2 * (N : ℂ)) α ev (by
    linear_combination (N : ℂ) * P.pair.left.value hs + (N : ℂ) * P.pair.right.value hs) l hl
  rw [nu,Int.cast_zero,mul_zero,sub_zero] at e
  have nz : (N : ℂ) ≠ 0 := by
    have := P.total hs
    have := P.tp
    have := P.bp
    have := P.cp
    exact_mod_cast (show N ≠ 0 by omega)
  apply mul_left_cancel₀ nz
  linear_combination (P.t : ℂ) * e -
    ((n l : ℂ) + P.b * conj (P.χ (of l.rep)) + P.c * conj (P.ξ (of l.rep))) * t +
    (P.t : ℂ) * conj (P.χ (of l.rep)) * (P.values hs).1 +
    (P.t : ℂ) * conj (P.ξ (of l.rep)) * (P.values hs).2

end Pattern
end Eight

end CatLib.IsNearIntegralAt
