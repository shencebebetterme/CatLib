/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:07:19 +08:00
-/
module

public import CatLib.NumberTheory.CongruenceProjection.Quartic
public import CatLib.GroupTheory.FiniteFourier
public import CatLib.Classification.RankFive.QuarticTrace.Conductors

/-! # The joint estimate on the three nontrivial quartic characters

If conductor five occurs, it occurs exactly once. At least one more
conductor must then be divisible by five, since the original character
is the quotient of two other nontrivial characters.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuartic
open CongruenceProjection QuarticTrace FiniteFourier Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [CommGroup G] {N : ℕ} [NeZero N]
    (π : (ZMod N)ˣ →* G) (onto : Function.Surjective π) (even : π (-1) = 1)
local notation "L" => (G →* ℂˣ)
local notation "χ" η => (MulChar.ofUnitHom (MonoidHom.comp η π) : DirichletCharacter ℂ N)

include onto in
omit [NeZero N] in
theorem pull_moves {η : L} (ne : η ≠ 1) : ∃ u, (χ η).toUnitHom u ≠ 1 := by
  by_contra! h
  apply ne
  apply MonoidHom.ext
  intro g
  obtain ⟨u, rfl⟩ := onto g
  exact (pull_unit π η u).symm.trans (h u)

include onto even in
omit [NeZero N] in
private theorem unique {η θ : L} (ne : η ≠ 1) (ne' : θ ≠ 1)
    (five : (DirichletCharacter.conductor (χ η)) = 5) (five' : (DirichletCharacter.conductor (χ θ)) = 5) : η = θ := by
  have e := even_five_unique _ _ (pull_even π even η) (pull_even π even θ)
    (pull_moves π onto ne) (pull_moves π onto ne') five five'
  apply MonoidHom.ext
  intro g
  obtain ⟨u, rfl⟩ := onto g
  rw [← pull_unit, ← pull_unit, e]

omit [NeZero N] in
private theorem another {η : L} (θ : L) (five : (DirichletCharacter.conductor (χ η)) = 5) :
    5 ∣ (DirichletCharacter.conductor (χ (η*θ))) ∨ 5 ∣ (DirichletCharacter.conductor (χ θ)) := by
  have e : (χ (η*θ)) * (χ θ)⁻¹ = χ η := by
    change MulChar.mulEquivToUnitHom.symm ((η*θ).comp π) *
      (MulChar.mulEquivToUnitHom.symm (θ.comp π))⁻¹ = MulChar.mulEquivToUnitHom.symm (η.comp π)
    rw [← map_inv, ← map_mul]
    apply congrArg
    ext x
    simp
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (χ (η*θ)) (χ θ)⁻¹
  rw [e, five, DirichletCharacter.conductor_inv] at h
  exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp (h.trans (Nat.lcm_dvd_mul _ _))

variable [Fintype G] (card : Fintype.card G = 4)

omit [NeZero N] in
include card in
private theorem triple [Fintype (G →* ℂˣ)] {η : L} (ne : η ≠ 1) :
    ∃ θ : L, θ ≠ 1 ∧ η*θ ≠ 1 ∧ η ≠ θ ∧ η ≠ η*θ ∧ θ ≠ η*θ ∧
      univ.erase 1 = {η, θ, η*θ} := by
  have size : Fintype.card L = 4 := card_dual.trans card
  have small : ({1, η, η⁻¹} : Finset L).card < (univ : Finset L).card := by
    rw [card_univ, size]
    have b := card_insert_le (1 : L) {η, η⁻¹}
    have c := card_insert_le η {η⁻¹}
    rw [card_singleton] at c
    omega
  obtain ⟨θ, -, out⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert, mem_singleton, not_or] at out
  have pr : η*θ ≠ 1 := by
    intro h
    have e := (mul_eq_one_iff_inv_eq (a := η) (b := θ)).mp h
    exact out.2.2 e.symm
  have n : η ≠ θ := Ne.symm out.2.1
  have n₁ : η ≠ η*θ := fun h => out.1 (mul_left_cancel (h.symm.trans (mul_one η).symm))
  have n₂ : θ ≠ η*θ := fun h => ne (mul_right_cancel (h.symm.trans (one_mul θ).symm))
  refine ⟨θ, out.1, pr, n, n₁, n₂, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp [insert_subset_iff, ne, out.1, pr]
  · rw [card_erase_of_mem (mem_univ _), card_univ, size,
      card_insert_of_notMem (by simp [n,n₁]), card_pair n₂]

include onto even card

omit [NeZero N] in
theorem sum_bound [Fintype (G →* ℂˣ)] :
    ∑ η ∈ (univ.erase 1 : Finset L), quarticBound (DirichletCharacter.conductor (χ η)) ≤ 11/5 := by
  by_cases ex : ∃ η : L, η ≠ 1 ∧ (DirichletCharacter.conductor (χ η)) = 5
  · obtain ⟨η, ne, five⟩ := ex
    obtain ⟨θ, t, p, n, n₁, n₂, e⟩ := triple card ne
    have b : (DirichletCharacter.conductor (χ θ)) ≠ 5 := fun h => n (unique π onto even ne t five h)
    have c : (DirichletCharacter.conductor (χ (η*θ))) ≠ 5 := fun h => n₁ (unique π onto even ne p five h)
    rw [e, sum_insert (by simp [n, n₁]), sum_insert (by simp [n₂]), sum_singleton]
    rcases another π θ five with d | d <;>
      simp only [quarticBound, five, ite_true, ite_eq_right b, ite_eq_right c, ite_eq_left d] <;>
      split_ifs <;> norm_num
  · have size : Fintype.card L = 4 := card_dual.trans card
    refine (sum_le_card_nsmul _ _ (7277/10000) ?_).trans ?_
    · intro η h
      have b : (DirichletCharacter.conductor (χ η)) ≠ 5 := fun e => ex ⟨η, (mem_erase.mp h).1, e⟩
      rw [quarticBound, ite_eq_right b]
      split <;> norm_num
    · rw [card_erase_of_mem (mem_univ _), card_univ, size, nsmul_eq_mul]
      norm_num

end CatLib.RankFive.PerfectQuartic
