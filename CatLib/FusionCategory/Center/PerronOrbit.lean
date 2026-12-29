/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:12:19 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalOrbit
public import CatLib.FusionCategory.Center.IndicatorColumn

/-! # The two compressed modular blocks on the dimension orbit

The blocks of the normalized center matrix and the second indicator
operator are Galois products of two field elements. This applies to
any spherical pivot, including on a sphericalization, as in Palcoux,
*Grothendieck rings of rank 5*, §5.2, formula (5.2).
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory IntermediateField FusionCenter InducedUnit
  CharacterProjector CongruenceProjection
open scoped Classical MatrixGroups IntermediateField
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "I" => SimpleClass C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "D" => (∑ a : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep a) ^ 2)
local notation "σ" => dimensionFieldLift C

/-- Reciprocal of the spherical global dimension. -/
def pivotalReciprocal : K :=
  ⟨D⁻¹, (K).inv_mem (spherical_global_mem_dimensionField p hs)⟩

/-- Pivotal value of the second-indicator class divided by the global dimension. -/
def pivotalIndicator : K :=
  ⟨(∑ i : I, secondIndicator p i.rep * pivotalDimension ℂ p i.rep) / D, by
    apply (K).div_mem _ (spherical_global_mem_dimensionField p hs)
    apply (K).sum_mem
    intro i _
    apply (K).mul_mem _ (pivotal_mem_dimensionField p hs i)
    rcases secondIndicator_simple p i.rep with h | h | h <;> simp [h]⟩

variable (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))

include hp in
theorem pivotalReciprocal_eq : pivotalReciprocal p hs = perronReciprocal C := by
  apply Subtype.ext
  simp only [pivotalReciprocal, perronReciprocal_val, hp, fusionGlobalFPDim_eq_sum,
    Complex.ofReal_sum, Complex.ofReal_pow]

theorem pivotalIndicator_eq : pivotalIndicator p hs = indicatorPerron p hs hp := by
  apply Subtype.ext
  simp only [pivotalIndicator, indicatorPerron_val, hp, fusionGlobalFPDim_eq_sum,
    Complex.ofReal_sum, Complex.ofReal_pow]

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "unit" => (fusionUnitClass (C := Center C) ℂ)
local notation "X" => pivotalLabels p hs
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => characterLabel p hs

theorem pivotalLabels_character_row (g : G) (χ : R) :
    S (X g) (A χ) = σ g ((dualCodegree χ)⁻¹) := by
  let i : (unit).rep.1 ≅ 𝟙_ C := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ)
  rw [pivotalLabels_row, show S unit (A χ) = S (A χ) unit from
    congrArg (· / _) (sMatrix_swap (r) unit (A χ)), (characterLabel_spec p hs χ).2.2,
    GrothendieckRing.of_iso i, GrothendieckRing.of_unit, map_one, one_div]

theorem pivotalLabels_first (g h : G) :
    S (X g) (X h) = ((g*h) (pivotalReciprocal p hs) : ℂ) := by
  change S (X g) (A (pivotalOrbit p hs h)) = _
  rw [pivotalLabels_character_row, pivotalOrbit_codegree, ← map_inv₀,
    dimensionFieldLift_mul C g h ((K).inv_mem (spherical_global_mem_dimensionField p hs))]
  exact dimensionFieldLift_apply C (g*h) (pivotalReciprocal p hs)

variable {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N:=N)
      (fun i => (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) i)⁻¹)
      (centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs)))
local notation "ζ" => ZMod.stdAddChar (1:ZMod N)
local notation "s" => inversion (ZMod N)

omit [NeZero N] in
theorem characterLabel_second (χ : R) :
    M.second (basisVector unit) (A χ) =
      (∑ i : I, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep)) / dualCodegree χ := by
  rw [M.second_coord]
  exact Restriction.inverse_indicator_column p hs (r) (centerBraidingTwist_induced p)
    χ (A χ) (characterLabel_spec p hs χ).2.2

omit [NeZero N] in
theorem pivotalLabels_second_vacuum (h : G) :
    M.second (basisVector unit) (X h) = (h (pivotalIndicator p hs) : ℂ) := by
  have fixed (i : I) : σ h (secondIndicator p i.rep) = secondIndicator p i.rep := by
    rcases secondIndicator_simple p i.rep with e | e | e <;> simp [e]
  change M.second (basisVector unit) (A (pivotalOrbit p hs h)) = _
  rw [characterLabel_second, pivotalOrbit_codegree, ← dimensionFieldLift_apply C h]
  simp only [pivotalIndicator, map_div₀, map_sum, map_mul, fixed, pivotalOrbit_apply]

variable (π : (ZMod N)ˣ →* (dimensionField C ≃ₐ[ℚ] dimensionField C))
    (hπ : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
        ∀ x : dimensionField C, (π u x : ℂ) = τ x)

include hπ in
theorem pivotalLabels_translate (surj : Function.Surjective π) (g : G) (i : L)
    (hi : (T i)⁻¹ = 1) (z : K) (h : M.second (basisVector unit) i = z) :
    M.second (basisVector (X g)) i = (g z : ℂ) := by
  obtain ⟨u, rfl⟩ := surj g
  obtain ⟨γ, power, diag⟩ := centerCyclotomicDiagonals p hs (r) (centerBraidingTwist_induced p) M
  have eq := M.galois_second_fixed u (γ u) (stdAddChar_one_primitive N) (power u)
    (diag u) (X 1) i (pivotalLabels_twist p hs 1) hi
  rw [pivotalLabels_move p hs M π hπ, mul_one, pivotalLabels_one p hs M, h] at eq
  exact eq.trans (hπ u (γ u).toRatAlgEquiv (power u) z).symm

include hπ in
theorem pivotalLabels_second (surj : Function.Surjective π) (g h : G) :
    M.second (basisVector (X g)) (X h) = ((g*h) (pivotalIndicator p hs) : ℂ) :=
  pivotalLabels_translate p hs M π hπ surj g (X h) (pivotalLabels_twist p hs h)
    (h (pivotalIndicator p hs)) (pivotalLabels_second_vacuum p hs M h)

end CatLib.IntrinsicSphericalization
