/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:50:08 +08:00
-/
module

public import CatLib.GroupTheory.SemidihedralLift
public import CatLib.GroupTheory.CentralMultiplier
import Mathlib.GroupTheory.Abelianization.Defs

/-! # The multiplier prime test for a semidihedral Sylow subgroup of order 16

Transfer to the abelianization of the subgroup lying over the Sylow
subgroup detects central elements of the derived group. In a central
extension of this semidihedral subgroup the kernel intersects the derived
group trivially, so the multiplier has no 2-part.
-/

public section
namespace CatLib.SatisfiesCentralMp

open Subgroup
open scoped commutatorElement

universe w
variable {S : Type*} [Group S]

/-- Test the central multiplier on a subgroup of index prime to p.
The condition only concerns the pullbacks of central extensions of S. -/
theorem of_derived_preimage (K : Subgroup S) {p : ℕ} (hp : p.Prime) (cop : ¬ p ∣ K.index)
    (test : ∀ (H : Type w) [Group H] [Finite H] (q : H →* S), Function.Surjective q →
      q.ker ≤ center H → ∀ x ∈ ⁅K.comap q,K.comap q⁆, q x = 1 → x = 1) :
    SatisfiesCentralMp.{w} S p := by
  have : Fact p.Prime := ⟨hp⟩
  intro H _ _ q sur cent d
  let N := K.comap q
  let D := q.ker ⊓ _root_.commutator H
  obtain ⟨z,ord⟩ := exists_prime_orderOf_dvd_card' (G := D) p d
  have hz := cent z.property.1
  have key (n : ℕ) (g : H) (_ : g⁻¹ * z.val ^ n * g ∈ N) :
      g⁻¹ * z.val ^ n * g = z.val ^ n := by
    rw [mem_center_iff.mp ((center H).pow_mem hz n) g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have ht := Abelianization.commutator_subset_ker
    (MonoidHom.transfer (Abelianization.of : N →* Abelianization N)) z.property.2
  rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_pow _ _ key,
    ← MonoidHom.mem_ker, Abelianization.ker_of] at ht
  have mem : z.val ^ N.index ∈ ⁅N,N⁆ := by
    rw [← N.map_subtype_commutator]
    exact ⟨_,ht,rfl⟩
  have pow := test H q sur cent _ mem (by
    rw [map_pow, MonoidHom.mem_ker.mp z.property.1, one_pow])
  have eq : z ^ N.index = 1 := Subtype.ext pow
  have bad := orderOf_dvd_of_pow_eq_one eq
  rw [ord, K.index_comap_of_surjective sur] at bad
  exact cop bad

/-- The semidihedral subgroup of order 16 is presented by an element
of order eight and an involution acting by the third power. -/
theorem of_semidihedral {a b : S} (ord : orderOf a = 8) (sq : b^2 = 1)
    (act : b*a*b⁻¹ = a^3) (cop : ¬ 2 ∣ (closure {a,b}).index) :
    SatisfiesCentralMp.{w} S 2 := by
  apply of_derived_preimage _ Nat.prime_two cop
  intro H _ _ q sur cent x hx eq
  obtain ⟨A,rfl⟩ := sur a
  obtain ⟨B,rfl⟩ := sur b
  exact Semidihedral.kernel_derived q cent ord sq act hx eq

end CatLib.SatisfiesCentralMp
