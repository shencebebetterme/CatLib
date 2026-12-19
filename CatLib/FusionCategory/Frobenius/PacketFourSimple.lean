/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:32:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFourReflections

/-! # Irreducibility of the four products of reflections -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.FourReflections
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "V" => Fin 4 → ℂ

theorem off_diagonal {i j : Fin 4} (ne : i ≠ j) :
    motion i (unitVec j) - unitVec j = fun _ => (-(1:ℂ) / 2) := by
  funext k
  rw [Pi.sub_apply,motion_eval]
  simp [unitVec,Ne.symm ne]
  ring

variable (X : Submodule ℂ (Fin 4 → ℂ))
  (stable : ∀ i, ∀ x ∈ X, motion i x ∈ X)
include stable

theorem isolate {x : V} (hx : x ∈ X) (i : Fin 4) (nz : x i ≠ 0) : unitVec i ∈ X := by
  have pair (j : Fin 4) (ne : i ≠ j) :
      x - (2 * x i) • unitVec i - (2 * x j) • unitVec j ∈ X := by
    rw [← change_signs _ _ _ ne]
    exact stable i _ (stable i _ (stable j _ hx))
  obtain ⟨j,ji⟩ := exists_ne i
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset (Fin 4)).card < Finset.univ.card from
        lt_of_le_of_lt Finset.card_le_two (by simp))
    exact ⟨k,by simpa using hk⟩
  have h := pair j ji.symm
  have g := stable i _ (stable i _ (stable k _ h))
  rw [change_signs _ _ _ ki.symm] at g
  have t := X.sub_mem (X.add_mem hx g) (X.add_mem h (pair k ki.symm))
  have a : (x - (2 * x i) • unitVec i - (2 * x j) • unitVec j) i = -x i := by
    simp [unitVec,ji]
    ring
  have b : (x - (2 * x i) • unitVec i - (2 * x j) • unitVec j) k = x k := by
    simp [unitVec,Ne.symm ki,Ne.symm kj]
  rw [a,b,mul_neg,neg_smul] at t
  have v : (4 * x i) • unitVec i ∈ X := by
    convert t using 1
    rw [show 4 * x i = 2 * x i + 2 * x i by ring,add_smul]
    abel
  exact (X.smul_mem_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) nz)).mp v

theorem irreducible (ne : X ≠ ⊥) : X = ⊤ := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have basis (j : Fin 4) : unitVec j ∈ X := by
    by_cases e : i = j
    · rw [← e]
      exact isolate X stable hx i hi
    have y := isolate X stable hx i hi
    apply isolate X stable (stable j _ y) j
    rw [← sub_add_cancel (motion j (unitVec i)) (unitVec i),off_diagonal (Ne.symm e),Pi.add_apply]
    norm_num [unitVec,e]
  apply top_unique
  intro z _
  have eq : z = ∑ j, (z j) • unitVec j := by
    funext k
    simp [Finset.sum_apply,unitVec]
  rw [eq]
  exact X.sum_mem fun j _ => X.smul_mem _ (basis j)

end CatLib.Frobenius.External.Chord.PacketTest.FourReflections
