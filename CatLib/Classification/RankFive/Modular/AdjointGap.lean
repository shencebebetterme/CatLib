/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:23:02 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointSpectrum

/-! # Strict diagonal bounds in the positive adjoint A₂ sector

For a primitive seventh root in the right half-plane, the two-step
and three-step chords of the regular heptagon are strictly longer
than an edge. The annular compression equation is therefore a strict
contraction on the paths with these phase gaps.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory FusionCenter
open scoped ComplexConjugate Real

/-- A choice of a phase for the positive model. -/
theorem exists_positive_phase : ∃ q : ℂ, IsPrimitiveRoot q 7 ∧ 0 < q.re := by
  refine ⟨_,Complex.isPrimitiveRoot_exp 7 (by decide),?_⟩
  rw [show (2 * (π : ℂ) * Complex.I / (↑(7 : ℕ) : ℂ)) =
    (↑(2 * π / 7 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_pos]

private theorem chord {q : ℂ} (h : IsPrimitiveRoot q 7) (pos : 0 < q.re)
    {m : ℕ} (lo : 2 ≤ m) (hi : m ≤ 5) : ‖1 - q‖ < ‖1 - q^m‖ := by
  have unit := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by decide)
  have nz : 0 < ‖1 - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne_one (by decide)).symm)
  have two : ‖1 - q‖ < ‖1 - q^2‖ := by
    rw [show 1 - q^2 = (1-q)*(1+q) by ring,norm_mul]
    refine lt_mul_of_one_lt_right nz (lt_of_lt_of_le ?_ (Complex.re_le_norm _))
    simpa using pos
  have three : ‖1 - q‖ < ‖1 - q^3‖ := by
    have fac : 1 - q^3 = (1-q)*q*(1+q+q⁻¹) := by
      have n := h.ne_zero (by decide)
      field_simp
      ring
    rw [fac,norm_mul,norm_mul,unit,mul_one]
    refine lt_mul_of_one_lt_right nz (lt_of_lt_of_le ?_ (Complex.re_le_norm _))
    rw [Complex.inv_eq_conj unit,Complex.add_re,Complex.add_re,Complex.conj_re,Complex.one_re]
    linarith
  have rev (a b : ℕ) (eq : a+b=7) : ‖1 - q^a‖ = ‖1 - q^b‖ := by
    have e : (1-q^a)*q^b = q^b-1 := by rw [sub_mul,one_mul,← pow_add,eq,h.pow_eq_one]
    rw [norm_sub_rev 1 (q ^ b),← e,norm_mul,norm_pow,unit,one_pow,mul_one]
  interval_cases m
  · exact two
  · exact three
  · rw [rev 4 3 rfl]; exact three
  · rw [rev 5 2 rfl]; exact two

/-- The phase gap, measured in steps around the heptagon. -/
def StrictGap (z i j : Fin 5) : Prop :=
  ∃ m : Fin 7, 2 ≤ m.val ∧ m.val ≤ 5 ∧
    (degree z + degree i + m.val) % 7 = (degree j * 2 + 5) % 7

instance (z i j : Fin 5) : Decidable (StrictGap z i j) := by
  unfold StrictGap
  infer_instance

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "t" => twistScalar ℂ r
local notation "q" => twistScalar ℂ r (e 3)

include h

theorem compression_bound (pos : 0 < Complex.re q) {z i j : Fin 5} (gap : StrictGap z i j) (a : ℂ)
    (eq : (t (e z) * t (e i) - (t (e j))^2 * q^5) * a =
      t (e z) * t (e i) * (q^2 - q^3)) : ‖a‖ < 1 := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨m,lo,hi,step⟩ := gap
  have root := primitive h r
  have red (n : ℕ) : q^(n%7) = q^n := by rw [root.eq_orderOf,pow_mod_orderOf]
  have rel : (t (e j))^2 * q^5 = t (e z) * t (e i) * q^m.val := by
    rw [(phases h r).2 j,(phases h r).2 z,(phases h r).2 i,
      ← pow_mul,← pow_add,← pow_add,← pow_add]
    exact (red _).symm.trans ((congrArg (q ^ ·) step.symm).trans (red _))
  rw [rel,← mul_one_sub,show q^2 - q^3 = q^2*(1-q) by ring] at eq
  have l := congrArg norm eq
  simp only [norm_mul,ribbonTwist_norm_one r,norm_pow,one_pow,one_mul] at l
  have gt := chord root pos lo hi
  apply (mul_lt_mul_iff_right₀ ((norm_nonneg _).trans_lt gt)).mp
  rw [mul_one,l]
  exact gt

end CatLib.AdjointThreeFour
