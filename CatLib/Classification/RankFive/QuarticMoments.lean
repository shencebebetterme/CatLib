/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:34:26 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticOrder

/-! # Integral mixed moments on the quartic orbit

Translate the four ratios while keeping the reciprocal codegrees
fixed. The omitted rational character contributes the same weight
to every translate. These are the nonnegative integers of equation
(6.2) of S. Palcoux, *Grothendieck rings of complex fusion categories,
rank 5*.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "e" => signedDimensionCharacter C

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "L" => dimensionField C
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "J" => characterPerm R
variable {γ : G}

namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

theorem complementary_weight : p.profile.q p.ψ = (p.b : ℝ)⁻¹ := by
  apply Complex.ofReal_injective
  change (conjugateMass C γ p.ψ : ℂ) = _
  rw [conjugateMass_eq,p.signed,map_natCast,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem ratio_automorphism (τ : G) (h : Γ) :
    τ (p.ratio h : ℂ) = (p.ratio ((τ.restrictNormal L)*h) : ℂ) := by
  let z : L := ⟨p.ratio h,p.ratio_mem h⟩
  exact (AlgEquiv.restrictNormal_commutes τ (L) z).symm.trans
    ((dimensionFieldLift_apply C _ z).symm.trans (p.ratio_action _ h))

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]

theorem weight_sum : ∑ g : Γ, p.weight g = 1 - 1/(p.b : ℝ) := by
  have h := p.profile.qsum
  rw [p.split_sum p.degree p.out,p.complementary_weight] at h
  rw [one_div]
  exact eq_sub_of_add_eq h

theorem pair_sum : ∑ g : Γ, p.weight g * p.ratio g = 1 - 1/(p.a : ℝ) := by
  have h := p.profile.xsum
  rw [p.split_sum p.degree p.out,p.ordinary] at h
  simp only [weight,ratio,p.profile.qa,one_div]
  exact eq_sub_of_add_eq h

theorem mixed (g : Γ) :
    ∃ n : ℕ, (∑ h : Γ, p.weight h * (p.ratio (g*h) - p.ratio h)) = n := by
  let τ := σ g⁻¹
  obtain ⟨m,me⟩ := induction_mixed_integer C p.full γ τ
  change ∑ χ : K, p.profile.q (p.profile.π τ χ) * p.profile.a χ = (m : ℝ) at me
  have bound : 1 ≤ (m : ℝ) := me ▸ p.profile.mixed τ
  have bm : (1 : ℤ) ≤ m := by exact_mod_cast bound
  have act (h : Γ) :
      p.profile.q (p.profile.π τ (J (σ h) (e))) = p.weight (g⁻¹*h) := by
    apply Complex.ofReal_injective
    rw [← p.profile.qaction]
    exact p.weight_action g⁻¹ h
  have fl : p.profile.π τ p.ψ = p.ψ := p.fixed τ
  rw [p.split_sum p.degree p.out,fl,p.profile.qa,p.ordinary] at me
  simp only [act] at me
  rw [← Equiv.sum_comp (Equiv.mulLeft g)] at me
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left] at me
  refine ⟨(m-1).toNat,?_⟩
  have eq : ((m-1).toNat : ℝ) = (m : ℝ) - 1 := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr bm),Int.cast_sub,Int.cast_one]
  simp only [mul_sub,Finset.sum_sub_distrib,p.pair_sum,eq,one_div]
  change (∑ h : Γ, p.weight h * p.ratio (g*h)) + (p.a : ℝ)⁻¹ = m at me
  linarith

end QuarticDeficit
end CatLib.RankFive
