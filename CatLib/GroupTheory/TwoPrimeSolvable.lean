/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:58:43 +08:00
-/
module

public import CatLib.RepresentationTheory.PrimePowerClass
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Group.Shrink

/-! # Burnside's two-prime solvability theorem

A Sylow subgroup has a nontrivial center. The conjugacy class of a central
element of that subgroup has size prime to the Sylow prime, hence is a power
of the other prime. Burnside's character lemma rules out a nonabelian simple
group, and induction passes to a proper normal subgroup and its quotient.

A prior Lean formalization of Burnside's theorem is Rado Kirov's
`OddOrder.Mathlib.RepresentationTheory.Burnside`. Here the class estimate uses
Mathlib's Sylow index and CatLib's character and root-average theorems.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupCharacter
open scoped Classical

/-- A finite group whose order divides a product of two prime powers is solvable. -/
private theorem solvable_small {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (G : Type) [Group G] [Finite G] (size : Nat.card G ∣ p ^ a * q ^ b) : Group.IsSolvable G := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  suffices H : ∀ n, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      n ∣ p ^ a * q ^ b → Group.IsSolvable G from H _ G rfl size
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ eq dvd
    subst n
    by_cases nontriv : Nontrivial G
    · let := nontriv
      by_cases normal : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
      · obtain ⟨N, hn, nb, nt⟩ := normal
        let := hn
        let := Fintype.ofFinite G
        let := Fintype.ofFinite N
        let := Fintype.ofFinite (G ⧸ N)
        have ns : Nat.card N < Nat.card G := by
          simp only [Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_not_surjective N.subtype N.subtype_injective
            (fun sur => nt ((MonoidHom.range_eq_top.mpr sur) ▸ N.range_subtype.symm))
        have qs : Nat.card (G ⧸ N) < Nat.card G := by
          simp only [Nat.card_eq_fintype_card]
          apply Fintype.card_lt_of_surjective_not_injective (QuotientGroup.mk' N)
            (QuotientGroup.mk'_surjective N)
          intro inj
          exact nb ((QuotientGroup.ker_mk' N).symm.trans ((QuotientGroup.mk' N).ker_eq_bot inj))
        let := ih _ ns N rfl (N.card_subgroup_dvd_card.trans dvd)
        let := ih _ qs (G ⧸ N) rfl (N.index_dvd_card.trans dvd)
        exact Group.isSolvable_of_subgroup_quotient N
      · let : IsSimpleGroup G := ⟨fun S h => by
          by_contra! neither
          exact normal ⟨S,h,neither.1,neither.2⟩⟩
        by_cases divides : q ∣ Nat.card G
        · let Q : Sylow q G := Classical.choice Sylow.nonempty
          have qle := Nat.le_of_dvd (Nat.card_pos (α := Q)) (Q.dvd_card_of_dvd_card divides)
          let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (hq.one_lt.trans_le qle)
          let := Q.isPGroup'.center_nontrivial (G := (Q : Subgroup G))
          obtain ⟨z, nz⟩ := exists_ne (1 : Subgroup.center (Q : Subgroup G))
          let g : G := z.val.val
          have ng : g ≠ 1 := fun h => nz (Subtype.ext (Subtype.ext h))
          have incl : (Q : Subgroup G) ≤ Subgroup.centralizer {g} := by
            intro x hx
            apply Subgroup.mem_centralizer_iff.mpr
            rintro y (rfl : y = g)
            exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp z.property ⟨x,hx⟩).symm)
          let m := (Subgroup.centralizer {g}).index
          have cp : m.Coprime q := (hq.coprime_iff_not_dvd.mpr
            (fun he => Q.not_dvd_index (he.trans (Subgroup.index_dvd_of_le incl)))).symm
          obtain ⟨t, _, hm⟩ := (Nat.dvd_prime_pow hp).mp ((cp.pow_right b).dvd_of_dvd_mul_right
            ((Subgroup.centralizer {g}).index_dvd_card.trans dvd))
          exact Group.isSolvable_of_comm (isMulCommutative_iff.mp (commutative_of_prime_power_class hp ng hm))
        · have cp := (hq.coprime_iff_not_dvd.mpr divides).symm.pow_right b
          let := (IsPGroup.of_card_dvd_pow (cp.dvd_of_dvd_mul_right dvd)).isNilpotent
          infer_instance
    · let := (not_nontrivial_iff_subsingleton.mp nontriv)
      infer_instance


/-- Burnside's two-prime theorem for a finite group in any universe.
The exponents can be zero and the primes can coincide. -/
theorem solvable_of_card_dvd_two_prime_powers {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (G : Type*) [Group G] [Finite G] (size : Nat.card G ∣ p ^ a * q ^ b) : Group.IsSolvable G := by
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let : Finite (Shrink.{0} G) := Finite.of_equiv G e.symm.toEquiv
  let := solvable_small hp hq (Shrink.{0} G) (Nat.card_congr e.toEquiv ▸ size)
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end CatLib.FiniteGroupCharacter
