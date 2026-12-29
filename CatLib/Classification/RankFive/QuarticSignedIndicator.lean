/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:46:03 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticProfile
public import CatLib.FusionCategory.Indicators.SignedTrace
public import CatLib.FusionCategory.Indicators.SignedOrthogonality

/-! # The signed indicator when the complementary codegree is four

In quartic degree the only complementary character of the signed
quotient is rational. At codegree four, parity and the lower trace bound
force its indicator value to vanish. The indicator trace and the
weighted norm on the dimension orbit are therefore one and five,
respectively. See Palcoux, *Grothendieck rings of rank 5*, §6.3, p. 12.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.SignedDeficit
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable [Fintype (SimpleClass (Cover C))]
local notation "I" => SimpleClass C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "H" => (signedGrothendieckRing C →+* ℂ)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "e" => signedDimensionCharacter C
local notation "σ" => dimensionFieldLift C
local notation "J" => characterPerm (signedGrothendieckRing C)
local notation "q" => signedReciprocal C
local notation "z" => signedIndicatorClass C
local notation "y" => signedIndicatorWeight C

private theorem reciprocal_orbit (g : G) :
    (g q : ℂ) = (f (J (σ g) (e)))⁻¹ := by
  rw [← dimensionFieldLift_apply C, signedReciprocal_val, map_inv₀,
    signedQuotientCodegree_conjugate]
  rfl

private theorem indicator_orbit (g : G) :
    (g y:ℂ) = J (σ g) (e) z / f (J (σ g) (e)) := by
  rw [← dimensionFieldLift_apply C, signedIndicatorWeight_val, map_div₀,
    signedQuotientCodegree_conjugate]
  rfl

omit [Fintype (SimpleClass (Cover C))] in
private theorem real_embedding (v : K) :
    (((v:ℂ).re:ℂ)) = (v:ℂ) :=
  Complex.conj_eq_iff_re.mp (dimensionField_conjugates_real C v 1)

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
variable {γ : ℂ ≃ₐ[ℚ] ℂ} (p : SignedDeficit C γ)
    (deg : Module.finrank ℚ (dimensionField C) = 4)
    (ψ : signedGrothendieckRing C →+* ℂ) (out : ψ ∈ p.profile.orbitᶜ)
    (hp : signedQuotientCodegree C ψ = 4)

include deg p

theorem quartic_separated : p.profile.Separated := by
  obtain ⟨χ, only, -⟩ := p.signed_complement deg
  exact p.profile.separated_of_complement fun i hi j hj _ =>
    ((only i).mp hi).trans ((only j).mp hj).symm

include out in
theorem complement_indicator_parity :
    ∃ k : ℤ, ψ z = f ψ + 2 * k := by
  obtain ⟨χ, only, fixed⟩ := p.signed_complement deg
  have eq := (only ψ).mp out
  rw [eq]
  apply signedIndicatorClass_parity C p.full (p.character_dual (p.quartic_separated deg))
  intro i
  obtain ⟨a, ha⟩ := integer_of_fixed_complex (signed_character_integral C χ ((B) i))
    (fun τ => DFunLike.congr_fun (fixed τ) ((B) i))
  exact ⟨a, ha.symm⟩

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]

include out hp

theorem reciprocal_trace_four : ∑ g : G, (g q:ℂ).re = 3/4 := by
  have h := signed_inverse_sum C p.full
  rw [p.split_sum deg out, hp] at h
  have t : ∑ g : G, (g q:ℂ) = 3/4 := by
    simp only [reciprocal_orbit]
    linear_combination h
  rw [← Complex.re_sum, t]
  norm_num

theorem signed_indicator_trace_four :
    ψ z = 0 ∧ (∑ g : G, (g y:ℂ).re) = 1 := by
  have hc := signed_unit_column C p.full z
  rw [signedIndicatorClass_repr, signedIndicatorCoefficient_unit, Int.cast_one,
    p.split_sum deg out, hp] at hc
  simp only [← indicator_orbit] at hc
  obtain ⟨n, hn⟩ := p.complement_indicator_parity deg ψ out
  rw [hp] at hn
  have eq : 2 * (∑ g : G, (g y:ℂ)) = -(n:ℂ) := by
    linear_combination 2*hc - 1/2*hn
  have tr : 2 * (∑ g : G, (g y:ℂ).re) = -(n:ℝ) := by
    simpa only [two_mul, Complex.add_re, Complex.re_sum, Complex.neg_re,
      Complex.intCast_re] using congrArg Complex.re eq
  have a := signed_trace_bounds C p.full
  dsimp only at a
  rw [deg, p.rank, p.reciprocal_trace_four deg ψ out hp] at a
  norm_num at a
  have lo : (-3:ℤ) < n := by exact_mod_cast (show (-3:ℝ) < n by linarith)
  have hi : n < -1 := by exact_mod_cast (show (n:ℝ) < -1 by linarith)
  have val : n = -2 := by omega
  rw [val] at hn tr
  norm_num at hn tr
  exact ⟨hn, by linarith⟩

theorem signed_indicator_norm_four :
    ∑ g : G, (g y:ℂ).re ^ 2 / (g q:ℂ).re = 5 := by
  have h := signedIndicatorClass_parseval C p.full (p.character_dual (p.quartic_separated deg))
  rw [p.split_sum deg out, (p.signed_indicator_trace_four deg ψ out hp).1, p.rank,
    zero_pow (by decide : 2≠0), zero_div, add_zero] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  push_cast at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h
  rw [real_embedding, real_embedding, indicator_orbit, reciprocal_orbit]
  field_simp [signedQuotientCodegree_ne C]

end CatLib.RankFive.SignedDeficit
