/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:57:49 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Residues
public import CatLib.FusionCategory.Indicators.ReciprocalOrbit

/-! # Rational residues of quartic conjugates and quotients

The codegree quotients in a pseudo-unitary category belong to the
Perron dimension ring. The unit column computes the residues of
`D/f` and `D/g(D)`. Inverting the latter yields all four conjugates,
and controls their pairwise ratios integrally.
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

namespace RationalRow
variable (r : RationalRow C)

private theorem quotient_mem (pu : IsPseudoUnitary C) (χ : R) : D / dualCodegree χ ∈ (d).range := by
  obtain ⟨Y, e⟩ := pu.codegree_object χ
  exact ⟨GrothendieckRing.of Y, by
    rw [RingHom.comp_apply, fusionFPCharacter_of, Complex.ofRealHom_eq_coe, e]⟩

private theorem dim_ne (g : G) : σ g D ≠ 0 :=
  (map_ne_zero _).mpr (by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne')

private theorem initial (pu : IsPseudoUnitary C) : r.order.Represents (-4) (D / r.f) := by
  apply CharacterOrder.Represents.of_trace
  · rw [← r.codegree]
    exact quotient_mem pu r.χ
  change ∃ k : ℤ, (∑ g : G, σ g (D / r.f) / σ g D) + (↑(-4 : ℤ) : ℂ) / r.f = k
  refine ⟨0, ?_⟩
  have e (g : G) : σ g (D / r.f) / σ g D = (r.f : ℂ)⁻¹ := by
    rw [map_div₀, map_natCast]
    have nz := dim_ne g
    rw [div_right_comm, div_self nz, one_div]
  simp only [e, sum_const, card_univ, r.card, nsmul_eq_mul]
  push_cast
  ring

private theorem ratio (pu : IsPseudoUnitary C) (h : G) :
    r.order.Represents 1 (D / σ h D) := by
  apply CharacterOrder.Represents.of_trace
  · have e := quotient_mem pu ((σ h).toRingHom.comp d)
    rw [dualCodegree_comp, fp_codegree] at e
    exact e
  change ∃ k : ℤ, (∑ g : G, σ g (D / σ h D) / σ g D) + (↑(1 : ℤ) : ℂ) / r.f = k
  refine ⟨1, ?_⟩
  have e (g : G) : σ g (D / σ h D) / σ g D = (σ (g*h) D)⁻¹ := by
    rw [map_div₀, dimensionFieldLift_mul C g h globalFPDim_mem_dimensionField,
      div_right_comm, div_self (dim_ne g), one_div]
  simp only [e, Int.cast_one, one_div]
  rw [show (∑ g : G, (σ (g*h) D)⁻¹) = ∑ g : G, (σ g D)⁻¹ from
    Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl), r.mass, sub_add_cancel]

private theorem inverse (pu : IsPseudoUnitary C) (h : G) :
    r.order.Represents 1 (σ h D / D) := by
  rw [← inv_div]
  apply (r.ratio pu h).inv
  · exact div_ne_zero (by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne') (dim_ne _)
  have e := pu.codegree_dNumber ((σ h).toRingHom.comp d) (σ h).symm
  rw [dualCodegree_comp, fp_codegree] at e
  change IsIntegral ℤ (σ h D / (σ h).symm (σ h D)) at e
  rwa [AlgEquiv.symm_apply_apply, ← inv_div] at e

/-- The normalized conjugates of the global dimension. -/
def root (g : G) : ℝ := ((r.f : ℝ) * (g (perronReciprocal C) : ℂ).re)⁻¹

theorem root_pos (g : G) : 0 < r.root g :=
  inv_pos.mpr (mul_pos (by exact_mod_cast r.fpos) (perronReciprocal_orbit_pos C g))

theorem root_val (g : G) : (r.root g : ℂ) = σ g D / r.f := by
  rw [root, Complex.ofReal_inv, Complex.ofReal_mul, perronReciprocal_real,
    perronReciprocal_orbit, Complex.ofReal_natCast, mul_inv_rev, inv_inv, div_eq_mul_inv]

theorem root_injective : Function.Injective r.root := by
  intro g h e
  have t := congrArg ((↑) : ℝ → ℂ) e
  rw [r.root_val, r.root_val] at t
  apply perron_codegree_injective r.rank r.irr σ (dimensionFieldLift_apply C)
  exact (div_left_inj' (by exact_mod_cast r.fpos.ne')).mp t

theorem root_galois (τ : A) (g : G) :
    τ (r.root g : ℂ) = (r.root ((AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℂ) K τ) * g) : ℂ) := by
  rw [r.root_val, r.root_val, map_div₀, map_natCast]
  let x : K := ⟨D, globalFPDim_mem_dimensionField⟩
  exact congrArg (· / (r.f : ℂ)) (((congrArg τ (dimensionFieldLift_apply C g x)).trans
    (AlgEquiv.restrictNormal_commutes τ K (g x)).symm).trans
      (dimensionFieldLift_apply C ((AlgEquiv.restrictNormalHom K τ) * g) x).symm)

theorem root_residue (pu : IsPseudoUnitary C) (g : G) : r.order.Represents (-4) (r.root g) := by
  have e := (r.initial pu).mul (r.inverse pu g)
  rw [mul_one] at e
  rw [r.root_val]
  convert e using 1
  have nz : D ≠ 0 := by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne'
  field_simp

theorem ratio_residue (pu : IsPseudoUnitary C) (g h : G) :
    r.order.Represents 1 ((r.root g : ℂ) / r.root h) := by
  have e := (r.inverse pu g).mul (r.ratio pu h)
  rw [mul_one] at e
  rw [r.root_val, r.root_val]
  convert e using 1
  have nz : D ≠ 0 := by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne'
  have nf : (r.f : ℂ) ≠ 0 := by exact_mod_cast r.fpos.ne'
  field_simp

end RationalRow
end PerfectQuartic
end CatLib.RankFive
