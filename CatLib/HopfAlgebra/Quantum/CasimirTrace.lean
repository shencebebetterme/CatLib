/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:24:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SerreCoefficients
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Reflection symmetry of traces on a quantum root string

A Casimir recurrence compares the trace with opposite powers of a torus
operator. Only commutation with the raising operator is required of the
endomorphism inserted in the trace. Periodicity extends the recurrence
past the singular quantum integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

namespace CasimirTrace
variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
variable (q : kˣ) (T : ℤ → Module.End k M) (E F : Module.End k M)
local notation "δ" => ((q : k) - (q : k)⁻¹)

/-- The rank-one quantum Casimir, scaled to remove denominators. -/
def casimir : Module.End k M :=
  δ ^ 2 • (F * E) + (q : k) • T 1 + (q : k)⁻¹ • T (-1)

variable (hT : ∀ m n, T m * T n = T (m+n))
  (hE : ∀ m, T m * E = weight q (m*2) • (E * T m))
  (hEF : ((q : k) - (q : k)⁻¹) • (E*F - F*E) = T 1 - T (-1))

include hEF in
theorem casimir_eq : casimir q T E F =
    δ ^ 2 • (E * F) + (q : k)⁻¹ • T 1 + (q : k) • T (-1) := by
  have h := congrArg (δ • ·) hEF
  rw [smul_smul, ← sq, smul_sub, smul_sub, sub_smul, sub_smul] at h
  rw [casimir]
  linear_combination (norm := abel) -h

include hE hEF in
theorem casimir_commute : Commute (casimir q T E F) E := by
  rw [Commute, SemiconjBy, casimir_eq q T E F hEF]
  have h := casimir_eq q T E F hEF
  nth_rw 2 [← h]
  rw [casimir, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_assoc, hE, hE,
    smul_smul, smul_smul]
  have he : (q : k)⁻¹ * weight q (1*2) = (q : k) := by
    rw [weight_eq, one_mul, zpow_ofNat, sq, inv_mul_cancel_left₀ q.ne_zero]
  have hf : (q : k) * weight q (-1*2) = (q : k)⁻¹ := by
    rw [weight_eq, neg_one_mul, zpow_neg, zpow_ofNat, sq, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ q.ne_zero, one_mul]
  rw [he,hf]

private theorem scalar_recurrence (m : ℤ) (x y z u : k)
    (ha : z = δ ^ 2 * u + (q : k) * x + (q : k)⁻¹ * y)
    (hb : z = δ ^ 2 * (weight q (m*2) * u) + (q : k)⁻¹ * x + (q : k) * y) :
    quantumInteger k q m * z =
      quantumInteger k q (m+1) * x + quantumInteger k q (m-1) * y := by
  have h : weight q m * z - weight q (-m) * z =
      (weight q m * q - weight q (-m) * (q : k)⁻¹) * x +
      (weight q m * (q : k)⁻¹ - weight q (-m) * q) * y := by
    nth_rw 1 [ha]
    nth_rw 1 [hb]
    rw [mul_add, mul_add, mul_add, mul_add]
    have e : weight q (-m) * (δ ^ 2 * (weight q (m*2) * u)) =
        weight q m * (δ ^ 2 * u) := by
      rw [mul_left_comm, ← mul_assoc (weight q (-m)), ← weight_add,
        show -m + m*2 = m by omega, mul_left_comm]
    rw [e]
    ring
  have w : weight q 1 = (q : k) := by rw [weight_eq, zpow_one]
  have w' : weight q (-1) = (q : k)⁻¹ := by rw [weight_eq, zpow_neg, zpow_one]
  simp only [quantumInteger, ← weight_eq, sub_eq_add_neg m, neg_add, neg_neg,
    weight_add, w, w', div_eq_mul_inv]
  rw [← sub_mul] at h
  calc
    _ = ((weight q m - weight q (-m)) * z) * δ⁻¹ := by ring
    _ = _ := by rw [h]; ring

local notation "tr" => LinearMap.trace k M

include hT hE hEF in
theorem recurrence (m : ℤ) (f : Module.End k M) (hf : Commute f E) :
    quantumInteger k q m * tr (T m * (casimir q T E F * f)) =
      quantumInteger k q (m+1) * tr (T (m+1) * f) +
        quantumInteger k q (m-1) * tr (T (m-1) * f) := by
  have he : tr (T m * (E * F * f)) = weight q (m*2) * tr (T m * (F * E * f)) := by
    rw [← mul_assoc, ← mul_assoc, hE, smul_mul_assoc, smul_mul_assoc, map_smul,
      smul_eq_mul, mul_assoc E, mul_assoc E, LinearMap.trace_mul_comm k E,
      mul_assoc, mul_assoc, hf.eq, mul_assoc]
  apply scalar_recurrence q m _ _ _ (tr (T m * (F*E*f)))
  · rw [casimir]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      smul_eq_mul, ← mul_assoc (T m) (T _), hT, sub_eq_add_neg]
  · rw [casimir_eq q T E F hEF]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      smul_eq_mul, ← mul_assoc (T m) (T _), hT, sub_eq_add_neg, he]

variable (p : ℕ) (hreg : ∀ n : ℕ, 0 < n → n < p → quantumInteger k q n ≠ 0)

include hT hE hEF hreg in
private theorem reflect_below (n : ℕ) (hn : n < p) (f : Module.End k M) (hf : Commute f E) :
    tr (T n * f) = tr (T (-(n : ℤ)) * f) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    cases n with
    | zero => simp
    | succ m =>
      apply mul_left_cancel₀ (hreg (m+1) (Nat.succ_pos _) hn)
      have h := recurrence q T E F hT hE hEF m f hf
      cases m with
      | zero =>
        have hz : quantumInteger k q 0 = 0 := by simp [quantumInteger]
        rw [Nat.cast_zero, zero_add, zero_sub, quantumInteger_neg, neg_mul, hz, zero_mul,
          ← sub_eq_add_neg] at h
        rw [Nat.cast_one]
        exact sub_eq_zero.mp h.symm
      | succ m =>
        have h' := recurrence q T E F hT hE hEF (-(m+1 : ℕ) : ℤ) f hf
        have hc := ih (m+1) (by omega) (by omega) (casimir q T E F * f)
          ((casimir_commute q T E F hE hEF).mul_left hf)
        have hl := ih m (by omega) (by omega) f hf
        rw [show (-(m+1 : ℕ) : ℤ) + 1 = -m by omega,
          show (-(m+1 : ℕ) : ℤ) - 1 = -(m+1+1 : ℕ) by omega,
          quantumInteger_neg, quantumInteger_neg, quantumInteger_neg,
          neg_mul, neg_mul, neg_mul, ← neg_add, neg_inj, add_comm (_ * _) (_ * _)] at h'
        rw [hc, ← Nat.cast_succ, show ((m+1 : ℕ) : ℤ) - 1 = m by omega, hl] at h
        exact add_right_cancel (h.symm.trans h')

include hT hE hEF hreg in
/-- Periodicity and the Casimir recurrence force equal traces at opposite
torus powers, even when the order exceeds the first quantum integer zero. -/
theorem trace_reflection (hp : 0 < p) (hper : ∀ m, T (m + 2*p) = T m)
    (n : ℤ) (f : Module.End k M) (hf : Commute f E) :
    tr (T n * f) = tr (T (-n) * f) := by
  have h (j : ℕ) : tr (T j * f) = tr (T (-(j : ℤ)) * f) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases lt_trichotomy j p with hj | rfl | hj
      · exact reflect_below q T E F hT hE hEF p hreg j hj f hf
      · rw [← hper (-(j : ℤ)), show -(j : ℤ) + 2*j = j by omega]
      · have h₁ : T (j : ℤ) = T (j - 2*(p : ℤ)) := by
          rw [← hper (j - 2*(p : ℤ)), sub_add_cancel]
        rw [h₁, ← hper (-(j : ℤ))]
        by_cases he : 2*p ≤ j
        · rw [show (j : ℤ) - 2*p = (j - 2*p : ℕ) by omega,
            show -(j : ℤ) + 2*p = -(j - 2*p : ℕ) by omega]
          exact ih _ (by omega)
        · rw [show (j : ℤ) - 2*p = -(2*p - j : ℕ) by omega,
            show -(j : ℤ) + 2*p = (2*p - j : ℕ) by omega]
          exact (ih _ (by omega)).symm
  rcases le_total 0 n with hn | hn
  · simpa only [Int.toNat_of_nonneg hn] using h n.toNat
  · simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr hn), neg_neg] using (h (-n).toNat).symm

end CasimirTrace
end CatLib.QuantumGroup
