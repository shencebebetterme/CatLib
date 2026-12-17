/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:52:10 +08:00
-/
module

public import CatLib.GroupTheory.CentralPrimeKernel
public import CatLib.GroupTheory.CyclicSylowTransfer

/-! # The central extension criterion for the multiplier prime

The central extension form of the multiplier obstruction in
Howlett–Isaacs, §7, is that the kernel meets the derived group in order
prime to p. It suffices to test central extensions, even for applications
where only the p-elements of the kernel are central.
-/

@[expose] public section
namespace CatLib

open Subgroup

universe w v

/-- The central extension test at p. In every finite central extension
of S the kernel meets the derived group in order prime to p. -/
def SatisfiesCentralMp (S : Type v) [Group S] (p : ℕ) : Prop :=
  ∀ (H : Type w) [Group H] [Finite H] (q : H →* S), Function.Surjective q →
    q.ker ≤ center H → ¬ p ∣ Nat.card (q.ker ⊓ commutator H : Subgroup H)

variable {S : Type v} [Group S] {p : ℕ} [prime : Fact p.Prime]

/-- Restrict the multiplier obstruction to central extensions and
apply Cauchy's theorem to the intersection. -/
theorem SatisfiesMp.central (mp : SatisfiesMp.{w} S p) : SatisfiesCentralMp.{w} S p := by
  intro H _ _ q sur cent div
  let D := q.ker ⊓ commutator H
  obtain ⟨x, ord⟩ := exists_prime_orderOf_dvd_card' (G := D) p div
  have pow : x.val ^ p ^ 1 = 1 := by
    rw [pow_one, ← ord]
    exact congrArg D.subtype (pow_orderOf_eq_one x)
  have eq := mp H q sur (fun _ he _ _ => cent he) x.val x.property.2 x.property.1 1 pow
  exact prime.out.ne_one (ord.symm.trans (orderOf_eq_one_iff.mpr (Subtype.ext eq)))

/-- For an extension whose kernel has central p-elements, divide out
its characteristic p-complement and use the central extension test. -/
theorem SatisfiesCentralMp.satisfiesMp (mp : SatisfiesCentralMp.{w} S p) :
    SatisfiesMp.{w} S p := by
  intro H _ _ q sur cent x hx hxq n pow
  obtain ⟨T, _, le, cop, hz⟩ := exists_central_quotient q.ker cent
  let π := QuotientGroup.mk' T
  let f := QuotientGroup.lift T q le
  have onto : Function.Surjective f := QuotientGroup.lift_surjective_of_surjective T q sur le
  have central : f.ker ≤ center (H ⧸ T) := by
    intro z h
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective T z
    exact hz ⟨y, h, rfl⟩
  have mem : π x ∈ f.ker ⊓ commutator (H ⧸ T) := by
    refine ⟨hxq, ?_⟩
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective T)]
    exact mem_map_of_mem π hx
  have e := CyclicSylow.eq_one_of_coprime (mp _ f onto central) mem
    (a := n) (by rw [← map_pow, pow, map_one])
  exact CyclicSylow.eq_one_of_coprime cop ((QuotientGroup.eq_one_iff _).mp e) pow

theorem satisfiesMp_iff_central : SatisfiesMp.{w} S p ↔ SatisfiesCentralMp.{w} S p :=
  ⟨SatisfiesMp.central, SatisfiesCentralMp.satisfiesMp⟩

end CatLib
