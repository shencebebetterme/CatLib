/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:35:21 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.CoverWeights
public import CatLib.FusionCategory.Indicators.PerronFourier

/-! # The joint Fourier bound on signed weights

We transport the preceding spherical estimate through the canonical
identification of dimension fields. The two weights have different
normalizations in the signed quotient. This proves the second half of
Palcoux, *Grothendieck rings of rank 5*, Lemma 5.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution CongruenceProjection IntermediateField
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "H" => (R →+* ℂ)
local notation "Q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "P" => coverPivotal C
local notation "hs" => coverPivotal_spherical C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "e" => signedDimensionCharacter C
local notation "E" => f (e)
variable [Fintype (SimpleClass (Cover C))]

local notation "K'" => dimensionField (Cover C)
local notation "G'" => (dimensionField (Cover C) ≃ₐ[ℚ] dimensionField (Cover C))
local notation "q" => signedReciprocal C
local notation "y" => signedIndicatorWeight C

private theorem eval_of_eq {U W : IntermediateField ℚ ℂ} (h : U = W)
    (g : U ≃ₐ[ℚ] U) (a : W) (b : U) (eq : (a:ℂ) = (b:ℂ)) :
    (AlgEquiv.autCongr (equivOfEq h) g a : ℂ) = (g b:ℂ) := by
  subst W
  have hab : a = b := Subtype.ext eq
  rw [hab, equivOfEq_rfl, AlgEquiv.autCongr_refl]
  rfl

/-- The identification of the Galois groups downstairs and upstairs. -/
def coverGalois : G ≃* G' := AlgEquiv.autCongr (equivOfEq (dimensionField_cover C).symm)

theorem coverGalois_eval (g : G) (a : K') (b : K) (eq : (a:ℂ) = (b:ℂ)) :
    (coverGalois C g a:ℂ) = (g b:ℂ) :=
  eval_of_eq (dimensionField_cover C).symm g a b eq

theorem coverGalois_reciprocal (g : G) :
    (coverGalois C g (pivotalReciprocal (P) (hs)) : ℂ) = (g q:ℂ) / 2 := by
  rw [coverGalois_eval C g (pivotalReciprocal (P) (hs)) (q / 2) (by
    rw [cover_reciprocal, ← (show (1:K)+1=2 from one_add_one_eq_two), IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_one, one_add_one_eq_two])]
  rw [map_div₀, ← (show (1:K)+1=2 from one_add_one_eq_two), map_add, map_one, IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_one,
    one_add_one_eq_two]

theorem coverGalois_indicator (g : G) :
    (coverGalois C g (pivotalIndicator (P) (hs)) : ℂ) = (g y:ℂ) :=
  coverGalois_eval C g _ y (cover_indicator C)

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]
  {N : ℕ} [NeZero N]
variable (π : (ZMod N)ˣ →* (dimensionField C ≃ₐ[ℚ] dimensionField C))
    (hπ : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
        ∀ x : dimensionField C, (π u x : ℂ) = τ x)

variable (η : (dimensionField C ≃ₐ[ℚ] dimensionField C) →* ℂˣ)

include hπ in
theorem signed_joint_bound (l m : ℂ) :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    Real.sqrt χ.conductor *
      ‖l * (∑ g : G, (η g:ℂ) * ((g q:ℂ) / 2)) + m * (∑ g : G, (η g:ℂ) * (g y:ℂ))‖ ≤
        jointNumerator χ.conductor (χ.primitiveCharacter 2) l m := by
  let j := coverGalois C
  let := Fintype.ofEquiv G j.toEquiv
  let π' : (ZMod N)ˣ →* G' := j.toMonoidHom.comp π
  have act (a : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ)
      (h : τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(a:ZMod N).val)
      (b : K') : (π' a b : ℂ) = τ b := by
    let w : K := equivOfEq (dimensionField_cover C) b
    exact (coverGalois_eval C (π a) b w rfl).trans (hπ a τ h w)
  let η' := η.comp j.symm.toMonoidHom
  have eq (g : G) : η' (j g) = η g := congrArg η (j.symm_apply_apply g)
  have comp : η'.comp π' = η.comp π := MonoidHom.ext fun a => eq (π a)
  have xsum : (∑ g : G', (η' g:ℂ) * (g (pivotalReciprocal (P) (hs)):ℂ)) =
      ∑ g : G, (η g:ℂ) * ((g q:ℂ)/2) := by
    rw [← Equiv.sum_comp j.toEquiv]
    apply Finset.sum_congr rfl
    intro g _
    change (η' (j g):ℂ) * (j g (pivotalReciprocal (P) (hs)):ℂ) = _
    rw [eq, show (j g (pivotalReciprocal (P) (hs)):ℂ) = _ from coverGalois_reciprocal C g]
  have ysum : (∑ g : G', (η' g:ℂ) * (g (pivotalIndicator (P) (hs)):ℂ)) =
      ∑ g : G, (η g:ℂ) * (g y:ℂ) := by
    rw [← Equiv.sum_comp j.toEquiv]
    apply Finset.sum_congr rfl
    intro g _
    change (η' (j g):ℂ) * (j g (pivotalIndicator (P) (hs)):ℂ) = _
    rw [eq, show (j g (pivotalIndicator (P) (hs)):ℂ) = _ from coverGalois_indicator C g]
  have bound := pivotal_joint_bound (P) (hs) π' act η' l m
  dsimp only at bound
  rw [comp, xsum, ysum] at bound
  exact bound

include hπ in
/-- At even conductor the sum of the signed reciprocal and indicator has
Fourier magnitude at most twice the reciprocal square root. -/
theorem signed_joint_even :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    Even χ.conductor →
      ‖∑ g : G, (η g:ℂ) * (g (q+y):ℂ)‖ ≤ 2 / Real.sqrt χ.conductor := by
  intro χ ev
  have h := signed_joint_bound C π hπ η 2 1
  have num : jointNumerator χ.conductor (χ.primitiveCharacter 2) 2 1 = 2 := by
    norm_num [jointNumerator, Nat.not_odd_iff_even.mpr ev]
  have A : 2 * (∑ g : G, (η g:ℂ) * ((g q:ℂ) / 2)) +
      1 * (∑ g : G, (η g:ℂ) * (g y:ℂ)) =
      ∑ g : G, (η g:ℂ) * (g (q+y):ℂ) := by
    rw [Finset.mul_sum, one_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [map_add, IntermediateField.coe_add]; ring
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    χ.conductor_ne_zero)))).mpr
  rw [mul_comm, ← num, ← A]
  exact h

end CatLib.IntrinsicSphericalization
