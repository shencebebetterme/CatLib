/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:00:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.PrimitiveUnitInversion
public import CatLib.FusionCategory.Center.PrimitiveIndicatorInversion

/-! # The categorical congruence kernel at prime-power twist levels -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)

/-- A common prime-power period for all twists suffices for inversion of every
primitive pair of indicator indices. -/
theorem centerPrimitiveInversion_of_prime_power {q d : ℕ} (prime : q.Prime)
    (period : ∀ i, twistScalar ℂ r i^(q^d) = 1) : CenterPrimitiveInversion p hs r ht := by
  let : NeZero (q^d) := ⟨pow_ne_zero _ prime.ne_zero⟩
  intro V a b cop v
  apply centerIndicator_unit_inversion p hs r ht period V a b cop _ v
  have c := Nat.isCoprime_iff_coprime.mp cop
  have alt : ¬ q ∣ a+1 ∨ ¬ q ∣ b+1 := by
    by_cases h : q ∣ a+1
    · exact Or.inr fun hb => prime.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd h hb)
    · exact Or.inl h
  apply alt.imp <;> intro h
  · exact (ZMod.isUnit_iff_coprime _ _).mpr ((prime.coprime_iff_not_dvd.mpr h).symm.pow_right _)
  · exact (ZMod.isUnit_iff_coprime _ _).mpr ((prime.coprime_iff_not_dvd.mpr h).symm.pow_right _)

/-- When the twist level divides a prime power, the canonical center action
kills the principal congruence subgroup at its own least twist level. -/
theorem centerCongruenceKernel_of_prime_power
    [IsFusionCategory ℂ (Center (Center C))] [Fintype (SimpleClass (Center (Center C)))]
    (r₂ : RibbonStructure (Center (Center C))) (ht₂ : CenterTwistInducedBy (centerPivotal p) r₂.toBraidingTwist)
    {q d : ℕ} (prime : q.Prime) (dvd : ribbonTwistLevel r ∣ q^d) : CenterCongruenceKernel p hs r ht := by
  have comp (X : Center C) : r.θ.hom.app X ≫ (drinfeldIso X).hom = (centerPivotal p).iso.hom.app X := by
    ext
    exact (congrArg ((r.θ.hom.app X).f ≫ ·) (centerDrinfeldIso_underlying X)).trans (ht X)
  have level := braidedPairTwistLevel r (centerPivotal p) comp (centerHopfCharacter_bijective p hs r ht).1 r₂ ht₂
    (centerPivotal_spherical hs)
  exact centerCongruenceKernel_of_primitiveInversion p hs r ht r₂ ht₂
    (centerPrimitiveInversion_of_prime_power p hs r ht prime ((ribbonTwistLevel_dvd_iff r _).mp dvd))
    (centerPrimitiveInversion_of_prime_power _ _ r₂ ht₂ prime ((ribbonTwistLevel_dvd_iff r₂ _).mp (level ▸ dvd)))

end CatLib.FusionCenter
