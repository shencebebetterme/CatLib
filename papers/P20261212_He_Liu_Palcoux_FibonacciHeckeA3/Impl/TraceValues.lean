/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Traces
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Braiding

/-! # Evaluating the three cyclotomic sums of Appendix A

The choice of primitive root is fixed by `φ = 1 + ζ¹² + ζ⁴⁸`.
The angle in each summand is taken modulo 60 as in `phase`.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Traces

/-- Evaluate the sixteen power-basis coefficients at the selected root. -/
noncomputable def eval (z : ℂ) (x : Fin 16 → ℤ) : ℂ :=
  ∑ i, (x i : ℂ) * z ^ i.val

open scoped goldenRatio
set_option maxHeartbeats 1200000

private theorem phi60 {z : ℂ} (prim : IsPrimitiveRoot z 60) :
    z^16 + z^14 - z^10 - z^8 - z^6 + z^2 + 1 = 0 := by
  have order {n : ℕ} (hn : 0 < n) (lt : n < 60) : z^n ≠ 1 := by
    intro h
    have := Nat.le_of_dvd hn ((prim.pow_eq_one_iff_dvd n).mp h)
    omega
  have half : z^30 = -1 := by
    have h : (z^30)^2 = 1^2 := by rw [← pow_mul, one_pow]; exact prim.pow_eq_one
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (order (by decide) (by decide))
  have nz {n : ℕ} (pos : 0 < n) (lt : n*2 < 60) : z^n + 1 ≠ 0 := by
    intro h
    apply order (n := n*2) (by omega) lt
    rw [pow_mul, eq_neg_of_add_eq_zero_left h]
    norm_num
  apply (mul_eq_zero.mp (show (z^16 + z^14 - z^10 - z^8 - z^6 + z^2 + 1) *
    ((z^10 + 1) * (z^6 + 1)) = 0 by linear_combination (z^2 + 1) * half)).resolve_right
  exact mul_ne_zero (nz (by decide) (by decide)) (nz (by decide) (by decide))

private theorem eval_shift {z : ℂ} (prim : IsPrimitiveRoot z 60) (x : Fin 16 → ℤ) :
    eval z (shift x) = z * eval z x := by
  have step : ∀ i : Fin 15, (i.succ : Fin 16) - 1 = i.castSucc := by decide
  have h := phi60 prim
  unfold eval
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i : Fin 16 => (x i : ℂ) * z ^ i.val)]
  simp only [shift, step, Fin.succ_ne_zero, ite_false, ite_true, Int.cast_add, Int.cast_mul,
    Int.cast_zero, Fin.val_succ, Fin.val_castSucc, add_mul, Finset.sum_add_distrib]
  simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul]
  norm_num [Fin.sum_univ_succ]
  linear_combination -(x 15 : ℂ) * h

/-- Evaluating a row of the powers table recovers the indicated power. -/
theorem eval_pow {z : ℂ} (prim : IsPrimitiveRoot z 60) (w : Fin 60) :
    eval z (powers w) = z ^ w.val := by
  induction w using Fin.induction with
  | zero => simp [eval, powers_correct.1]
  | succ w ih =>
    have eq : w.succ = w.castSucc + 1 := (show ∀ i : Fin 59, i.succ = i.castSucc + 1 by decide) w
    have key : powers w.succ = shift (powers w.castSucc) := by
      funext i
      rw [eq, powers_correct.2]
    rw [key, eval_shift prim, ih, Fin.val_succ, Fin.val_castSucc, pow_succ, mul_comm]

/-- Addition of exponents modulo sixty computes multiplication of powers. -/
theorem eval_add {z : ℂ} (prim : IsPrimitiveRoot z 60) (w t : Fin 60) :
    eval z (powers (w + t)) = z ^ w.val * z ^ t.val := by
  rw [eval_pow prim, Fin.val_add, ← pow_eq_pow_mod _ prim.pow_eq_one, pow_add]

variable {z : ℂ} (prim : IsPrimitiveRoot z 60) (emb : (φ : ℂ) = 1 + z^12 + z^48)

include prim emb in
private theorem eval_atom (k : Fin 7) (p : ℤ) (r s : Fin 29) :
    eval z (atom k p r s) = fusion r s * (scaledS r k : ℂ) * (scaledS s 0 : ℂ) *
      z ^ (phase p r s).val := by
  let x := scaledSKey r k
  let y := scaledSKey s 0
  let a := x.1 * y.1 + x.2 * y.2
  let b := x.1 * y.2 + x.2 * y.1 + x.2 * y.2
  let w := phase p r s
  have coeff : (a : ℂ) + b * (φ : ℂ) = (scaledS r k : ℂ) * (scaledS s 0 : ℂ) := by
    have h : (φ : ℂ)^2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
    simp only [a,b,x,y,scaledS, Int.cast_add, Int.cast_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_intCast]
    linear_combination -((scaledSKey r k).2 : ℂ) * (scaledSKey s 0).2 * h
  by_cases nz : fusion r s = 0
  · simp [eval, atom, nz]
  have eq : eval z (atom k p r s) = (fusion r s : ℂ) * (((a:ℂ) + b) * eval z (powers w) +
      b * (eval z (powers (w+12)) + eval z (powers (w+48)))) := by
    simp only [eval, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [atom, nz, ite_false, a,b,x,y,w]
    push_cast
    ring
  rw [eq, eval_add prim w 12, eval_add prim w 48, eval_pow prim, mul_assoc (fusion r s : ℂ),
    ← coeff, emb]
  change (fusion r s : ℂ) * (((a:ℂ) + b) * z ^ w.val +
    b * (z ^ w.val * z ^ 12 + z ^ w.val * z ^ 48)) = _
  unfold w
  ring

/-- Complex trace numerator with the phase reduced modulo 60. -/
noncomputable def numerator (z : ℂ) (k : Fin 7) (p : ℤ) : ℂ :=
  ∑ r, ∑ s, (fusion r s : ℂ) * (scaledS r k : ℂ) * (scaledS s 0 : ℂ) *
    z ^ (phase p r s).val

include prim emb in
private theorem numerator_eq (k : Fin 7) (p : ℤ) (n : ℤ)
    (h : ∀ i, traceCoeff k p i = if i = 0 then n else 0) : numerator z k p = n := by
  have eq : numerator z k p = eval z (traceCoeff k p) := by
    simp only [numerator, ← eval_atom prim emb, eval, traceCoeff, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i r => ∑ s, (atom k p r s i : ℂ) * z ^ i.val)]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  simp [eq, eval, h]

include prim emb in
/-- All three trace sums, including the conjugate phase in the indicator. -/
theorem trace_values :
    numerator z 0 2 = 3600 ∧ numerator z 5 2 = 7200 ∧ numerator z 0 (-3) = 7200 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using numerator_eq prim emb 0 2 3600 (fun i => (trace_coeffs i).1)
  · simpa using numerator_eq prim emb 5 2 7200 (fun i => (trace_coeffs i).2.1)
  · simpa using numerator_eq prim emb 0 (-3) 7200 (fun i => (trace_coeffs i).2.2)

open CategoryTheory MonoidalCategory BraidedCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

include prim emb in
/-- From the modular trace formula, cyclic rotation fixes the entire
two-dimensional space of invariant tensors. -/
theorem rotation (P : PivotalStructure C) (U : C)
    (tr : LinearMap.trace ℂ _ (cyclicRotationLinear ℂ P U 2) = numerator z 0 (-3) / 3600)
    (dim : Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject U 3) = 2) :
    cyclicRotationLinear ℂ P U 2 = 1 := by
  apply propositionA1_rotation P U _ dim
  rw [tr, (trace_values prim emb).2.2]
  norm_num

include prim emb in
/-- The two trace formulas give the algebra criterion with no separate
braiding-action hypothesis. -/
theorem etale_iff [BraidedCategory C] (θ : BraidingTwist C) {U : C} [Simple U]
    (hu : θ.θ.hom.app U = 𝟙 U) (dim : 1 < fusionFPDim ℂ U)
    (d₀ : Module.finrank ℂ (𝟙_ C ⟶ U ⊗ U) = 1)
    (d₁ : Module.finrank ℂ (U ⟶ U ⊗ U) = 2)
    (t₀ : LinearMap.trace ℂ _ (Linear.rightComp ℂ (𝟙_ C) (β_ U U).hom) = numerator z 0 2 / 3600)
    (t₁ : LinearMap.trace ℂ _ (Linear.rightComp ℂ U (β_ U U).hom) = numerator z 5 2 / 3600)
    (p : U ⊗ U ⟶ 𝟙_ C) (nz : p ≠ 0) :
    (∃ B : Mon C, IsConnectedEtaleAlgebraObject ℂ B.X ∧ Nonempty (B.X ≅ (𝟙_ C) ⊞ U)) ↔
      ∃ t : U ⊗ U ⟶ U, Q t = K p := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  obtain ⟨a,b,_⟩ := trace_values prim emb
  have line := (simple_hom_finrank_swap ℂ (𝟙_ C) (U ⊗ U)).symm.trans d₀
  refine propositionA2_iff dim line (fixes_outgoing θ hu (FusionCenter.twist_tensorUnit θ) ?_)
    (fixes_outgoing θ hu hu ?_) p nz
  · rw [t₀, a, d₀]
    norm_num
  · rw [t₁, b, d₁]
    norm_num

end CatLib.MoritaClassification.Traces
