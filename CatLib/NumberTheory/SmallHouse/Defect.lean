/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:34:51 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.ShortSupport

/-! # The possible failure of conjugate pairing at eleven -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {u a : Fin 11 → ℂ}

theorem pairing_or_defect (root : ∀ i, u i ^ 11 = 1) (inj : Function.Injective u)
    (zero : u 0 = 1) (card : (supportOf a).card = 6)
    (real : ∀ k < 11, k ≠ 0 → conj (wave (supportOf a) u a k) = wave (supportOf a) u a k) :
    Harmonic.Paired (supportOf a) u a ∨ (0 ∈ supportOf a ∧
      ∀ i ∈ supportOf a, i ≠ 0 → a i = a 0 - conj (a 0)) := by
  let s := supportOf a
  let t := s.image u
  let r := s.image (conj ∘ u)
  have ci : Function.Injective (conj ∘ u) := Complex.conjAe.injective.comp inj
  have e := real_defect (p := 11) (s := s) (b := a) (by decide) root
    (fun k hk ok => real k hk (ok (by decide)))
  by_cases ok : conj (wave s u a 0) - wave s u a 0 = 0
  · left
    intro i hi
    apply partner_of_coeff inj hi (mem_filter.mp hi).2
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by decide : (11:ℕ) ≠ 0))
      (sub_eq_zero.mp ((e _ (root i)).trans ok))
  right
  have all : univ.image u ⊆ t ∪ r := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    by_contra h
    rw [mem_union,not_or] at h
    apply ok
    rw [← e _ (root i),coeff_missing _ h.1,coeff_missing _ h.2,mul_zero,sub_self]
  have z : (conj ∘ u) 0 = u 0 := by simp [zero]
  have h0 : 0 ∈ s := by
    rcases mem_union.mp (all (mem_image.mpr ⟨0,mem_univ _,rfl⟩)) with h|h
    · obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact inj eq ▸ hi
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact ci (eq.trans z.symm) ▸ hi
  have unique : (t ∩ r).card ≤ 1 := by
    have b := card_le_card all
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at b
    have l := card_union_add_card_inter t r
    have ct : t.card = 6 := (card_image_of_injective _ inj).trans card
    have cr : r.card = 6 := (card_image_of_injective _ ci).trans card
    omega
  have both : u 0 ∈ t ∩ r := mem_inter.mpr
    ⟨mem_image.mpr ⟨0,h0,rfl⟩,mem_image.mpr ⟨0,h0,z⟩⟩
  refine ⟨h0,fun i hi ne => ?_⟩
  have miss : u i ∉ r := fun h => ne (inj (card_le_one.mp unique (u i)
    (mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,h⟩) (u 0) both))
  have q := (e _ (root i)).trans (e _ (root 0)).symm
  have l := coeff_self (b := conj ∘ a) ci h0
  rw [z] at l
  rw [coeff_missing _ miss,coeff_self inj hi,l,coeff_self inj h0] at q
  simp only [Function.comp_apply] at q
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by decide : (11:ℕ) ≠ 0) : (↑(11:ℕ):ℂ) ≠ 0)
  linear_combination -q


theorem defect_sum (card : (supportOf a).card = 6) (z : 0 ∈ supportOf a)
    (same : ∀ i ∈ supportOf a, i ≠ 0 → a i = a 0 - conj (a 0)) (f : ℂ → ℝ) :
    ∑ i, f (a i) = f (a 0) + 5*f (a 0 - conj (a 0)) + 5*f 0 := by
  have left (i) (h : i ∈ (supportOf a).erase 0) : f (a i) = f (a 0 - conj (a 0)) := by
    rw [same i (mem_of_mem_erase h) (mem_erase.mp h).1]
  have right (i) (h : i ∈ (supportOf a)ᶜ) : f (a i) = f 0 := by
    rw [show a i = 0 by simpa [supportOf] using h]
  rw [← sum_add_sum_compl (supportOf a),← add_sum_erase _ _ z,
    sum_congr (s₁ := (supportOf a).erase 0) rfl left,sum_congr (s₁ := (supportOf a)ᶜ) rfl right,
    sum_const,sum_const,card_erase_of_mem z,card_compl,Fintype.card_fin,card]
  norm_num


variable {m : ℕ} {w b c : ℂ}

theorem Sample.defect_mass (A : Sample (m*11)) (hm : 0 < m) (hd : ¬ 11 ∣ m)
    (hw : IsPrimitiveRoot w 11) (ha : ∀ i, a i ∈ R m)
    (f : ∀ F : ℂ → ℝ, ∑ i, F (a i) = F b + 5*F c + 5*F 0) :
    2*A.mass (eval w a) = A.mass b + A.mass (b-c) + 5*A.mass c := by
  have h := A.fresh hm (by decide) dvd_rfl ha hd hw
  have row (z : ℂ) := f (fun t => A.mass (z-t))
  rw [f (fun z => ∑ j, A.mass (z-a j))] at h
  simp only [row,sub_self,sub_zero,zero_sub,A.mass_neg,A.mass_zero,f A.mass] at h
  rw [A.mass_sub_comm c b] at h
  push_cast at h
  linarith

theorem Sample.defect_units (A : Sample (m*11)) (hm : 0 < m) (hd : ¬ 11 ∣ m)
    (hw : IsPrimitiveRoot w 11) (ha : ∀ i, a i ∈ R m) (card : (supportOf a).card = 6)
    (z : 0 ∈ supportOf a) (same : ∀ i ∈ supportOf a, i ≠ 0 → a i = a 0 - conj (a 0))
    (mass : A.mass (eval w a) < 23/6) :
    IsOfFinOrder (a 0) ∧ IsOfFinOrder (a 0 - conj (a 0)) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((supportOf a).erase 0).card by
    rw [card_erase_of_mem z,card]; decide)
  have nz : a 0 - conj (a 0) ≠ 0 := by
    rw [← same i (mem_of_mem_erase hi) (mem_erase.mp hi).1]
    exact (mem_filter.mp (mem_of_mem_erase hi)).2
  have m0 := ring_mono (dvd_mul_right m 11) (ha 0)
  have mc := sub_mem m0 (conj_mem m0)
  have h := A.defect_mass hm hd hw ha (defect_sum card z same)
  rw [sub_sub_cancel,A.mass_conj m0] at h
  exact ⟨A.torsion_of_mass_lt A.pos dvd_rfl m0 (mem_filter.mp z).2
    (by linarith [A.one_le_mass mc nz]),A.torsion_of_mass_lt A.pos dvd_rfl mc nz
    (by linarith [A.one_le_mass m0 (mem_filter.mp z).2])⟩

end CatLib.CyclotomicMean
