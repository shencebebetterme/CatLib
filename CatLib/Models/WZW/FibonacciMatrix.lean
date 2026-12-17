/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:06:44 +08:00
-/
module

public import CatLib.Models.WZW.F4LevelOne
public import CatLib.Modular.WZW.Fusion
public import CatLib.Modular.WZW.Balancing

/-! # Kac–Peterson matrices for the two Fibonacci models

In rank two, orthogonality fixes the second diagonal entry to be the
negative of the vacuum entry. Balancing then determines the square of
the fundamental dimension from its twist. The Weyl sine product selects
the positive root. This identifies both chiralities, including their
tensor multiplicities, with the general WZW formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Fibonacci
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private theorem phase_equation : q ^ 2 + (q ^ 2)⁻¹ = -(1 + u) := by
  field_simp [q_ne_zero]
  grind [q_sq, u_sq]

private theorem rankTwo_entries {t : DynkinType} {k : ℕ} (x : Weight t k)
    (ne : x ≠ Weight.vacuum t k)
    (cases' : ∀ a : Weight t k, a = Weight.vacuum t k ∨ a = x)
    (phase : x.twist + x.twist⁻¹ = -(1 + u)) :
    (x.qdim : ℂ) = 1 + u ∧
      t.normalizedS k x x = -t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) := by
  let v := Weight.vacuum t k
  let S := t.normalizedS k
  have sum (f : Weight t k → ℂ) : ∑ i, f i = f v + f x := by
    have all : Finset.univ = ({v,x} : Finset (Weight t k)) := by
      ext i
      simpa only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton] using
        cases' i
    rw [all, Finset.sum_pair ne.symm]
  have dual : t.charge k x = x := (cases' _).resolve_left (fun h =>
    ne ((t.charge k).injective (h.trans (t.charge_vacuum k).symm)))
  have diag : S x x = -S v v := by
    have h := congrFun (congrFun (t.normalizedS_square k) v) x
    change (S ^ 2) v x = _ at h
    rw [pow_two, Matrix.mul_apply, sum] at h
    have zero : (t.charge k).permMatrix ℂ v x = 0 := by
      simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, v, ne.symm]
    rw [zero, mul_comm (S v v), ← mul_add] at h
    exact eq_neg_of_add_eq_zero_right
      ((mul_eq_zero.mp h).resolve_left (t.normalizedS_vacuum_ne_zero k x))
  refine ⟨?_,diag⟩
  have unit : t.verlinde k x x v = 1 := by
    rw [t.verlinde_unit, dual, ite_eq_left rfl]
  have dim := t.verlinde_qdim k x x
  have bal := t.balancing k x x
  rw [sum, unit] at dim bal
  simp only [v, Weight.qdim_vacuum, Weight.twist_vacuum, Complex.ofReal_one, one_mul] at dim bal
  change S v v * (1 + t.verlinde k x x x * x.twist * (x.qdim : ℂ)) =
    x.twist * S x x * x.twist at bal
  rw [diag] at bal
  have eq : 1 + x.twist * ((x.qdim : ℂ)^2 - 1) = -x.twist ^ 2 := by
    apply mul_left_cancel₀ (show S v v ≠ 0 from t.normalizedS_vacuum_ne_zero k v)
    linear_combination bal - S v v * x.twist * dim
  have sq : (x.qdim : ℂ) ^ 2 = (1 + u) ^ 2 := by
    apply mul_left_cancel₀ x.twist_ne_zero
    have ep := congrArg (x.twist * ·) phase
    rw [mul_add, mul_inv_cancel₀ x.twist_ne_zero] at ep
    linear_combination eq - ep - x.twist * u_sq
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_right
  intro h
  have h' : x.qdim = -(1 + (Real.sqrt 5 - 1) / 2) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
    exact h
  linarith [x.qdim_pos, Real.sqrt_nonneg 5]

private theorem fibonacci_matrix {t : DynkinType} {k : ℕ} (x : Weight t k)
    (cases' : ∀ a : Weight t k, a = Weight.vacuum t k ∨ a = x)
    (e : Weight t k ≃ Fibonacci.Label) (ev : e (Weight.vacuum t k) = .vacuum)
    (ex : e x = .tau) (phase : x.twist + x.twist⁻¹ = -(1 + u)) (a b : Weight t k) :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) * Fibonacci.S (e a) (e b) =
      t.normalizedS k a b := by
  have ne : x ≠ Weight.vacuum t k := fun h =>
    (show Fibonacci.Label.tau ≠ .vacuum by decide) (ex.symm.trans ((congrArg e h).trans ev))
  obtain ⟨dim,diag⟩ := rankTwo_entries x ne cases' phase
  rcases cases' a with ha | ha <;> rcases cases' b with hb | hb <;> rw [ha,hb]
  · simp [ev, Fibonacci.S, Fibonacci.dimension]
  · rw [t.normalizedS_vacuum_qdim k x, dim, ev, ex, mul_comm]
    rfl
  · rw [t.normalizedS_symmetric k x, t.normalizedS_vacuum_qdim k x, dim, ev, ex, mul_comm]
    rfl
  · simp [ex, Fibonacci.S, diag]

namespace G2LevelOne

theorem twist_eq_phase : ω₂.twist = (q ^ 2)⁻¹ := by
  have h : ω₂.twist = SlTwo.twist 3 (SlTwo.fibonacciWeight .tau) := by
    rw [Weight.twist, casimir_fundamental, DynkinType.dualCoxeter_G₂]
    change Complex.exp _ = Complex.exp (Real.pi * Complex.I *
      (((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) + 2)) / (2 * (((3 : ℕ) : ℂ) + 2)))
    congr 1
    push_cast
    ring
  rw [h, SlTwo.twist_fibonacci, Fibonacci.twist, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]

/-- The positive Fibonacci braiding realizes the `G₂` Kac–Peterson formula. -/
theorem hopfLink_normalizedS (a b : Label) :
    DynkinType.G₂.normalizedS 1 (Weight.vacuum _ _) (Weight.vacuum _ _) *
      (RibbonCategory.ribbon (C := Category)).sMatrix ℂ (labels a) (labels b) =
        DynkinType.G₂.normalizedS 1 a b := by
  rw [sMatrix_eq]
  exact fibonacci_matrix ω₂ cases_weight weight rfl rfl (by
    rw [twist_eq_phase, inv_inv, add_comm, phase_equation]) a b

theorem qdim_fundamental : (ω₂.qdim : ℂ) = 1 + Fibonacci.u :=
  (rankTwo_entries ω₂ (by decide) cases_weight (by
    rw [twist_eq_phase, inv_inv, add_comm, phase_equation])).1

theorem verlinde_finrank (a b c : Label) :
    DynkinType.G₂.verlinde 1 a b c =
      (Module.finrank ℂ (line c ⟶ line a ⊗ line b) : ℂ) := by
  refine (DynkinType.G₂.categorical_verlinde 1 (RibbonCategory.ribbon (C := Category))
    labels rfl _ hopfLink_normalizedS a b c).trans ?_
  let E (x : Label) : (labels x).rep ≅ line x :=
    SimpleClass.repOfIso (GradedVec.line ℂ (weight x))
  exact congrArg Nat.cast (Linear.homCongr ℂ (E c) (E a ⊗ᵢ E b)).finrank_eq

end G2LevelOne

namespace F4LevelOne

theorem twist_eq_phase : ω₄.twist = q ^ 2 := by
  rw [Weight.twist, casimir_fundamental, DynkinType.dualCoxeter_F₄,
    SlTwo.fibonacci_q_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The reverse Fibonacci braiding realizes the `F₄` Kac–Peterson formula. -/
theorem hopfLink_normalizedS (a b : Label) :
    DynkinType.F₄.normalizedS 1 (Weight.vacuum _ _) (Weight.vacuum _ _) *
      (RibbonCategory.ribbon (C := Category)).sMatrix ℂ (labels a) (labels b) =
        DynkinType.F₄.normalizedS 1 a b := by
  rw [sMatrix_eq]
  exact fibonacci_matrix ω₄ cases_weight weight rfl rfl (by
    rw [twist_eq_phase, phase_equation]) a b

theorem qdim_fundamental : (ω₄.qdim : ℂ) = 1 + Fibonacci.u :=
  (rankTwo_entries ω₄ (by decide) cases_weight (by
    rw [twist_eq_phase, phase_equation])).1

theorem verlinde_finrank (a b c : Label) :
    DynkinType.F₄.verlinde 1 a b c =
      (Module.finrank ℂ (line c ⟶ line a ⊗ line b) : ℂ) := by
  refine (DynkinType.F₄.categorical_verlinde 1 (RibbonCategory.ribbon (C := Category))
    labels rfl _ hopfLink_normalizedS a b c).trans ?_
  let E (x : Label) : (labels x).rep ≅ line x :=
    SimpleClass.repOfIso (GradedVec.line ℂ (weight x))
  exact congrArg Nat.cast (Linear.homCongr ℂ (E c) (E a ⊗ᵢ E b)).finrank_eq

end F4LevelOne
end CatLib.WZW
end
