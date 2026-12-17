/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:48:02 +08:00
-/
module

public import CatLib.GroupTheory.CoprimeInertia
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FinCases

/-! # A semidihedral Sylow 2-subgroup of PSL(3,3)

On the first two coordinates take multiplication by α and the Frobenius
map in the basis 1, α of the quadratic extension, with α² = α + 1.
Both determinants are −1. Acting by −1 on the remaining coordinate puts
both matrices in SL. The fourth power of the first matrix is nonscalar,
so the element still has order eight in the projective group.
-/

@[expose] public section
namespace CatLib.PSLPrime
open Matrix Subgroup
open scoped MatrixGroups

/-- Two elements satisfying the semidihedral relations generate a group
of order sixteen. -/
theorem semidihedral_card {G : Type*} [Group G] {a b : G}
    (ha : orderOf a = 8) (hb : b ^ 2 = 1) (rel : b * a * b⁻¹ = a ^ 3) :
    Nat.card (Subgroup.closure ({a, b} : Set G)) = 16 := by
  have norm : zpowers b ≤ normalizer (zpowers a : Set G) := by
    rw [zpowers_le, mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    change zpowers (b * a * b⁻¹) = zpowers a
    rw [rel]
    apply le_antisymm
    · exact zpowers_le.mpr ((zpowers a).pow_mem (mem_zpowers _) _)
    · rw [zpowers_le, mem_zpowers_pow_iff, ha]
      decide
  have outside : b ∉ zpowers a := by
    intro h
    have c : Commute b a := by
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
      exact (Commute.refl a).zpow_left k
    rw [c.eq, mul_inv_cancel_right] at rel
    have pow : a ^ 2 = 1 := by
      apply mul_right_cancel (b := a)
      rw [one_mul, ← pow_succ]
      exact rel.symm
    have d := orderOf_dvd_of_pow_eq_one pow
    rw [ha] at d
    exact (by decide : ¬ 8 ∣ 2) d
  have two : (zpowers a).relIndex (zpowers b) = 2 := by
    have dv := (zpowers a).relIndex_dvd_card (zpowers b)
    rw [Nat.card_zpowers] at dv
    exact (Nat.dvd_prime Nat.prime_two |>.mp (dv.trans (orderOf_dvd_of_pow_eq_one hb))).resolve_left
      (fun h => outside (relIndex_eq_one.mp h (mem_zpowers _)))
  have eq : Subgroup.closure ({a, b} : Set G) = zpowers a ⊔ zpowers b := by
    apply eq_of_forall_ge_iff
    intro H
    simp only [closure_le, Set.insert_subset_iff, SetLike.mem_coe, Set.singleton_subset_iff,
      sup_le_iff, zpowers_le]
  rw [eq, ← (zpowers a).relIndex_mul_card (zpowers a ⊔ zpowers b),
    inf_of_le_left le_sup_left, CoprimeInertia.relIndex_sup_of_normalizes norm rfl,
    inf_relIndex_right, two, Nat.card_zpowers, ha]

namespace Three

variable (F : Type*) [Field F]

/-- Multiplication by α on the plane, corrected to determinant one. -/
def gen : SL(3,F) :=
  ⟨!![0, 1, 0; 1, 1, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩

/-- Frobenius on the plane, corrected to determinant one. -/
def frob : SL(3,F) :=
  ⟨!![1, 1, 0; 0, -1, 0; 0, 0, -1], by simp [Matrix.det_fin_three]⟩

theorem frob_square : frob F ^ 2 = 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_one, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frob, Matrix.mul_apply, Fin.sum_univ_three]

variable {F} (three : (1 : F) + 1 = -1)
include three

theorem gen_square : (gen F ^ 2).val = !![1, 1, 0; 1, -1, 0; 0, 0, 1] := by
  rw [SpecialLinearGroup.coe_pow, sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gen, Matrix.mul_apply, Fin.sum_univ_three, three]

theorem gen_fourth : (gen F ^ 4).val = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  rw [show 4 = 2 + 2 from rfl, pow_add, SpecialLinearGroup.coe_mul, gen_square three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, three]

theorem relation : frob F * gen F * (frob F)⁻¹ = gen F ^ 3 := by
  rw [mul_inv_eq_iff_eq_mul, pow_succ (gen F) 2]
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, gen_square three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frob, gen, Matrix.mul_apply, Fin.sum_univ_three, three]

/-- The fourth power has distinct first and third diagonal entries,
so passage to the central quotient does not reduce the order. -/
theorem projective_order :
    orderOf (QuotientGroup.mk' (center SL(3,F)) (gen F)) = 8 := by
  have noncentral : gen F ^ 4 ∉ center SL(3,F) := by
    intro mem
    obtain ⟨r, _, eq⟩ := SpecialLinearGroup.mem_center_iff.mp mem
    rw [gen_fourth three] at eq
    have e₀ : r = -1 := by simpa [scalar_apply] using congrArg (fun M => M 0 0) eq
    have e₂ : r = 1 := by simpa [scalar_apply] using congrArg (fun M => M 2 2) eq
    have bad : (1 : F) + 1 = 1 := three.trans (e₀.symm.trans e₂)
    exact one_ne_zero (add_right_cancel (bad.trans (zero_add _).symm))
  have power : gen F ^ 8 = 1 := by
    apply Subtype.ext
    rw [show 8 = 4 + 4 from rfl, pow_add, SpecialLinearGroup.coe_mul,
      gen_fourth three, SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · rw [← map_pow]
    exact fun h => noncentral ((QuotientGroup.eq_one_iff _).mp h)
  · rw [← map_pow, show 2 ^ (2 + 1 : ℕ) = 8 from rfl, power, map_one]

end Three

/-- A semidihedral subgroup of odd index in PSL(3,3). -/
theorem psl33_sylow {F : Type*} [Field F] [Finite F] (hq : Nat.card F = 3) :
    ∃ a b : PSL(3,F), orderOf a = 8 ∧ b ^ 2 = 1 ∧ b * a * b⁻¹ = a ^ 3 ∧
      ¬ 2 ∣ (Subgroup.closure {a,b}).index := by
  let := Fintype.ofFinite F
  have card : Fintype.card F = 3 := (Nat.card_eq_fintype_card (α := F)).symm.trans hq
  have three : (1 : F) + 1 = -1 := by
    have h := FiniteField.cast_card_eq_zero F
    rw [card] at h
    exact eq_neg_of_add_eq_zero_left (by convert h using 1; norm_num)
  let π := QuotientGroup.mk' (center SL(3,F))
  let a := π (Three.gen F)
  let b := π (Three.frob F)
  have ha : orderOf a = 8 := Three.projective_order three
  have hb : b ^ 2 = 1 := by rw [← map_pow, Three.frob_square, map_one]
  have rel : b * a * b⁻¹ = a ^ 3 := by
    rw [← map_inv, ← map_mul, ← map_mul, Three.relation three, map_pow]
  refine ⟨a, b, ha, hb, rel, ?_⟩
  have sl : Nat.card SL(3,F) = 5616 := by
    rw [card_SL_field, Fin.prod_univ_three, card]
    decide
  have dv : Nat.card PSL(3,F) ∣ 5616 :=
    (card_quotient_dvd_card (center SL(3,F))).trans sl.dvd
  rw [← (Subgroup.closure {a, b}).index_mul_card, semidihedral_card ha hb rel] at dv
  intro even
  exact (by decide : ¬ 2 * 16 ∣ 5616) ((Nat.mul_dvd_mul even (dvd_refl 16)).trans dv)

end CatLib.PSLPrime
