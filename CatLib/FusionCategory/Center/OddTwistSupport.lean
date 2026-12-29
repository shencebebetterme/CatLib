/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:57:00 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.TwoPrimaryDivisibility
public import CatLib.FusionCategory.Codegree.OddSupport
public import CatLib.Modular.RibbonModularRelation
public import CatLib.FusionCategory.Center.IndicatorColumn

/-! # Odd twist support of a character column

The power of a full rotation determined by half the twist order acts by
minus one. Repeated 2-divisibility and separation of an isolated character
force its restriction value to vanish. This proves the support implication
at two in Lemma 4.3 of S. Palcoux, *Grothendieck rings of complex fusion
categories: rank 5*. It requires no positivity or self-duality hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory InducedUnit CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "L" => SimpleClass (Center C)
local notation "T" => twistScalar ℂ r

include hs ht

omit [Fintype (SimpleClass C)] in
theorem two_primary_twist_multiplicity (W : L) (even : Even (orderOf (T W))) :
    ∃ v : ℕ, ∀ (X : C) (n : ℕ), 2^(n-v) ∣
      Module.finrank ℂ ((W.rep.1ᘁ : C) ⟶ tensorPowerObject X (2^n)) := by
  obtain ⟨t,eq⟩ := even
  have pos := orderOf_pos_iff.mpr
    (twistScalar_isOfFinOrder ℂ r W (Vafa.simpleTwist_isOfFinOrder ℂ r W))
  have minus : (T W)^t = -1 := by
    have sq : ((T W)^t)^2 = 1 := by rw [sq,← pow_add,← eq,pow_orderOf_eq_one]
    exact (sq_eq_one_iff.mp sq).resolve_left
      ((IsPrimitiveRoot.orderOf _).pow_ne_one_of_pos_of_lt (by omega) (by omega))
  obtain ⟨v,h⟩ := exists_two_pow_dvd_of_turn p hs
  let W' := fusionDualClass ℂ W
  have turn (X : C) (m : ℕ) :
      (generalizedRotationLinear ℂ W'.rep p X m ^ (m+1)) ^ t = -1 := by
    rw [generalizedRotationLinear_pow_simple p r ht,smul_pow,inv_pow,ribbonTwist_dual,
      minus,inv_neg_one,neg_one_smul,one_pow]
  refine ⟨v,fun X n => ?_⟩
  let e : W'.rep.1 ≅ (W.rep.1ᘁ : C) :=
    (Center.forget C).mapIso (fusionDualClassRepIso ℂ W)
  rw [← (Linear.homCongr ℂ e (Iso.refl (tensorPowerObject X (2^n)))).finrank_eq]
  exact h _ t turn X n

theorem odd_codegree_restriction (e : SimpleClass C ≃ R) (χ : R)
    {z : ℂ} {f : ℕ} (iz : IsIntegral ℤ z) (hf : dualCodegree χ * z = f) (odd : Odd f)
    (W : L) (even : Even (orderOf (T W))) :
    χ (GrothendieckRing.of W.rep.1) = 0 := by
  obtain ⟨v,h⟩ := two_primary_twist_multiplicity p hs r ht W even
  exact Codegree.vanishing_of_divisible_moments e W.rep.1 v h χ iz hf odd.coprime_two_left

theorem odd_twist_support (e : SimpleClass C ≃ R) (χ : R)
    {z : ℂ} {f : ℕ} (iz : IsIntegral ℤ z) (hf : dualCodegree χ * z = f) (odd : Odd f)
    (A : L) (row : ∀ W, centerNormalizedS p r A W =
      χ (GrothendieckRing.of W.rep.1) / dualCodegree χ)
    (W : L) (nonzero : centerNormalizedS p r A W ≠ 0) :
    Odd (orderOf (T W)) := by
  by_contra h
  apply nonzero
  rw [row,odd_codegree_restriction p hs r ht e χ iz hf odd W
    (Nat.not_odd_iff_even.mp h),zero_div]

end CatLib.FusionCenter
