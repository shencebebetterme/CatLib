/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:55:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NilpotentBraids
public import CatLib.FusionCategory.Frobenius.LevelIntegrality
public import CatLib.FusionCategory.Frobenius.SmallLevelSplitting

/-! # The remaining three-strand test outside the group-theoretical and nilpotent cases -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter Disk.Slots
set_option backward.isDefEq.respectTransparency false

variable {M : Type 1} [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) (hm : r.IsModular ℂ)

namespace Disk.Slots
include hm

theorem pure_integral_prime_power (integral : IsIntegralFusion (C := M) ℂ)
    {p a : ℕ} (hp : p.Prime) (level : ribbonTwistLevel r ∣ p ^ a) : PureSplitting M :=
  group_theoretical_pure_splitting (group_theoretical_of_prime_power_level r hm integral hp level)

theorem nilpotent_of_weak_prime_power_level (w : IsWeaklyIntegralFusion (C := M) ℂ)
    {p a : ℕ} (hp : p.Prime) (level : ribbonTwistLevel r ∣ p ^ a) :
    IsNilpotentFusion M := by
  obtain ⟨d,m,hd,dvd⟩ := global_dvd_level_pow r hm w
  have h : d ∣ p ^ (a * m) := by rw [pow_mul]; exact dvd.trans (pow_dvd_pow_of_dvd level m)
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  exact nilpotent_of_primePower hp hd

theorem pure_weak_prime_power (w : IsWeaklyIntegralFusion (C := M) ℂ)
    {p a : ℕ} (hp : p.Prime) (level : ribbonTwistLevel r ∣ p ^ a) :
    PureSplitting M :=
  nilpotent_pure_splitting (nilpotent_of_weak_prime_power_level r hm w hp level)

theorem pure_weak_odd_prime_power (w : IsWeaklyIntegralFusion (C := M) ℂ)
    {p a : ℕ} (hp : p.Prime) (odd : Odd p) (level : ribbonTwistLevel r ∣ p ^ a) :
    PureSplitting M := by
  obtain ⟨d,m,hd,dvd⟩ := global_dvd_level_pow r hm w
  have od : Odd d := Odd.of_dvd_nat (show Odd ((p ^ a) ^ m) from odd.pow.pow)
    (dvd.trans (pow_dvd_pow_of_dvd level m))
  apply pure_integral_prime_power r hm _ hp level
  exact isIntegralFusion_of_odd_globalFPDim ℂ (show Odd (d : ℤ) by exact_mod_cast od)
    (by simpa using hd)

theorem pure_through_four (level : ribbonTwistLevel r ≤ 4) : PureSplitting M := by
  by_cases small : ribbonTwistLevel r ≤ 2
  · exact pure_small_level M r small
  have cases : ribbonTwistLevel r = 3 ∨ ribbonTwistLevel r = 4 := by omega
  have integral := integral_of_quadratic_level r hm (by omega)
    (by rcases cases with h|h <;> rw [h] <;> decide)
  rcases cases with h|h
  · exact pure_integral_prime_power r hm integral (a := 1) (by decide : Nat.Prime 3)
      (by rw [h]; decide)
  · exact pure_integral_prime_power r hm integral (a := 2) Nat.prime_two (by rw [h]; decide)

end Disk.Slots

namespace External

/-- The remaining splitting input after the ordered boundary induction. -/
def RemainingThreeBraids : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M), r.IsModular ℂ → 5 ≤ ribbonTwistLevel r →
      ¬ IsGroupTheoreticalFusion ℂ M → ¬ IsNilpotentFusion M → ThreeSplitting M

theorem modularThreeBraids_iff_remaining : ModularThreeBraids ↔ RemainingThreeBraids := by
  rw [modularThreeBraids_iff]
  refine ⟨fun h M _ _ _ r hr hi _ _ => h M r hr (by omega),?_⟩
  intro h M _ _ _ r hr _
  by_cases gt : IsGroupTheoreticalFusion ℂ M
  · exact fun X S _ => group_theoretical_pure_splitting gt X S 3
  by_cases nil : IsNilpotentFusion M
  · exact fun X S _ => nilpotent_pure_splitting nil X S 3
  rcases le_or_gt 5 (ribbonTwistLevel r) with hi|lo
  · exact h M r hr hi gt nil
  · exact fun X S _ => pure_through_four r hr (by omega) X S 3

end External
end CatLib.Frobenius
