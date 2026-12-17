/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:14:19 +08:00
-/
module

public import CatLib.GroupTheory.PSL2Order
public import CatLib.GroupTheory.AffineDegree

/-! # The split torus test for PSL₂

An odd prime dividing q−1 lies in a cyclic torus of index prime to p.
Every proper subgroup of PSL₂ has index strictly larger than the order
of that torus, by the affine action of the upper triangular subgroup.
This supplies both Howlett–Isaacs conditions without Dickson's list.
-/

@[expose] public section
noncomputable section
namespace CatLib.PSL2Prime

open Subgroup Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

universe w
variable {F : Type*} [Field F]

/-- The diagonal torus in SL₂. -/
def diagonalHom (F : Type*) [Field F] : Fˣ →* SL(2,F) where
  toFun a := diag2 a a.ne_zero
  map_one' := by
    apply Subtype.ext
    simp [diag2_coe, funext_iff]
  map_mul' a b := by
    apply Subtype.ext
    simp [diag2_coe, diagonal_mul_diagonal, mul_comm]

theorem diagonalHom_injective : Function.Injective (diagonalHom F) := by
  intro a b h
  have e := congrArg (fun x : SL(2,F) => x.val 0 0) h
  exact Units.ext (by simpa [diagonalHom, diag2_coe] using e)

/-- The projective image of the split torus. -/
def splitTorus (F : Type*) [Field F] : Subgroup PSL(2,F) :=
  (diagonalHom F).range.map (QuotientGroup.mk' _)

/-- The projective image of a unipotent translation. -/
def translation (a : F) : PSL(2,F) :=
  QuotientGroup.mk' _ (Matrix.SpecialLinearGroup.transvection zero_ne_one a : SL(2,F))

theorem translation_add (a b : F) : translation (a+b) = translation a * translation b := by
  rw [translation, transvection_add, map_mul]
  rfl

theorem translation_zero : translation (0 : F) = 1 := by
  rw [translation, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', transvection_mem_center_iff]

theorem translation_one_ne : translation (1 : F) ≠ 1 := by
  rw [translation, Ne, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', transvection_mem_center_iff]
  exact one_ne_zero

/-- A nonidentity projective diagonal acts on the translations by
a scalar different from one. -/
theorem split_scales (t : splitTorus F) (nt : t ≠ 1) :
    ∃ r : F, r ≠ 1 ∧ ∀ x : F, (t : PSL(2,F)) * translation x =
      translation (r*x) * (t : PSL(2,F)) := by
  obtain ⟨d, hd, e⟩ := t.2
  obtain ⟨a, rfl⟩ := hd
  let π := QuotientGroup.mk' (center SL(2,F))
  have te : (t : PSL(2,F)) = π (diag2 a a.ne_zero) := e.symm
  refine ⟨(a : F)^2, ?_, ?_⟩
  · intro h
    apply nt
    apply Subtype.ext
    rw [te, Subgroup.coe_one, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨a, by simpa using h, ?_⟩
    have hi : (a : F)⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using h)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2_coe, hi, scalar_apply]
  · intro x
    rw [te]
    have eq := congrArg π (Matrix.commutator_diag2_transvection (a : F) a.ne_zero x _ rfl)
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at eq
    change π (diag2 a a.ne_zero) * translation x * _ * (translation x)⁻¹ =
      translation (x * ((a : F)^2 - 1)) at eq
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ← translation_add,
      mul_sub, mul_one, sub_add_cancel, mul_comm x] at eq
    exact eq

variable [Finite F]

instance cyclic_splitTorus : IsCyclic (splitTorus F) := by
  have : IsCyclic (diagonalHom F).range :=
    isCyclic_of_surjective _ (diagonalHom F).rangeRestrict_surjective
  exact isCyclic_of_surjective _ ((QuotientGroup.mk' (center SL(2,F))).subgroupMap_surjective _)

/-- A proper subgroup has index exceeding the projective split torus order. -/
theorem split_order_lt_index (hF : 4 ≤ Nat.card F)
    (J : Subgroup PSL(2,F)) (proper : J ≠ ⊤) :
    Nat.card (splitTorus F) < J.index := by
  let Ω := PSL(2,F) ⧸ J
  let U (a : F) (x : Ω) := translation a • x
  apply AffineDegree.card_lt (T := splitTorus F) U
  · intro x
    simp [U, translation_zero]
  · intro a b x
    simp [U, translation_add, mul_smul]
  · intro t nt
    obtain ⟨r, nr, e⟩ := split_scales t nt
    refine ⟨r,nr,fun a x => ?_⟩
    change (t : PSL(2,F)) • translation a • x = translation (r*a) • (t : PSL(2,F)) • x
    rw [← mul_smul, e, mul_smul]
  · obtain ⟨x,ne⟩ := moves_coset hF J proper translation_one_ne
    exact ⟨x,1,ne⟩

/-- The index of the projective split torus divides q(q+1). -/
theorem split_index_dvd (F : Type*) [Field F] [Finite F] :
    (splitTorus F).index ∣ Nat.card F * (Nat.card F + 1) := by
  have e : Nat.card (diagonalHom F).range = Nat.card F - 1 :=
    (Nat.card_congr (MonoidHom.ofInjective diagonalHom_injective).toEquiv).symm.trans
      (Nat.card_units F)
  have h := (diagonalHom F).range.index_mul_card
  rw [card_sl_two, e] at h
  have he := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt
    (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F))) h
  exact ((diagonalHom F).range.index_map_dvd (QuotientGroup.mk'_surjective _)).trans he.dvd

/-- The Howlett–Isaacs conditions for every odd prime divisor of q−1. -/
theorem split_prime (hF : 4 ≤ Nat.card F) {p : ℕ} (hp : p.Prime)
    (odd : p ≠ 2) (dvd : p ∣ Nat.card F - 1) :
    p ∣ Nat.card PSL(2,F) ∧ SatisfiesMp.{w} PSL(2,F) p ∧ SatisfiesCp PSL(2,F) p := by
  have two : ¬ p ∣ 2 := fun d => odd ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one)
  have cop : ¬ p ∣ (splitTorus F).index := by
    intro d
    rcases hp.dvd_mul.mp (d.trans (split_index_dvd F)) with a | a
    · exact hp.not_dvd_one (by convert Nat.dvd_sub a dvd using 1; omega)
    · exact two (by convert Nat.dvd_sub a dvd using 1; omega)
  refine ⟨dvd_psl_of_dvd_sl hp odd (by rw [card_sl_two]; exact dvd_mul_of_dvd_right dvd _),
    multiplier_of_cyclic_index _ hp cop, ?_⟩
  intro J sol n eq
  have d : p ^ n ∣ (splitTorus F).index * Nat.card (splitTorus F) := by
    rw [index_mul_card, ← eq]
    exact J.index_dvd_card
  have d' := ((hp.coprime_iff_not_dvd.mpr cop).pow_left n).dvd_of_dvd_mul_left d
  exact (split_order_lt_index hF J (proper_of_solvable hF J sol)).not_ge
    (eq.symm ▸ Nat.le_of_dvd Nat.card_pos d')

end CatLib.PSL2Prime
