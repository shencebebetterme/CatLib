/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:27:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitPolynomial

/-! # Integral constants on an orbit by averaging powers

Given an integral polynomial constant on the orbit, raise its lift to
successive powers and average coefficientwise. The result is invariant.
The single logarithmic loss in making its coefficients integral disappears
in the limit, so the original constant belongs to the valuation ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open Finset MvPolynomial
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I ι : Type*} [Fintype I] {K : Type*} [Field K] {d : I → ℕ}
    {w : AbsoluteValue K ℝ≥0} {n m p B : ℕ}

def averaged (n : ℕ) (P : OrbitPoly d ι K) : MvPolynomial ι K :=
  ∑ a ∈ P.support, monomial a (integrate d n (P.coeff a))

theorem coeff_averaged (P : OrbitPoly d ι K) (a : ι →₀ ℕ) :
    (averaged n P).coeff a = integrate d n (P.coeff a) := by
  rw [averaged, coeff_sum]
  simp only [coeff_monomial, sum_ite_eq']
  split
  · rfl
  · rw [notMem_support_iff.mp ‹a ∉ P.support›, map_zero]

omit [Fintype I] in
private theorem expand_evaluate (P : OrbitPoly d ι K) (y : ι → K)
    (r : GroupTuple d K → GroupTuple d K) :
    (fun g => evaluate (r g) y P) =
      ∑ a ∈ P.support, (a.prod (fun i k => y i ^ k)) • (fun g => P.coeff a (r g)) := by
  funext g
  conv_lhs => rw [as_sum P]
  rw [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [evaluate, eval₂Hom_monomial, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem eval_averaged (P : OrbitPoly d ι K) (y : ι → K) :
    eval y (averaged n P) = integrate d n (fun g => evaluate g y P) := by
  rw [expand_evaluate P y (fun t => t), averaged, map_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul, eval_monomial, smul_eq_mul, mul_comm]

variable [CharZero K]

theorem translate_evaluate {P : OrbitPoly d ι K} (h : CoeffRegular w n P)
    (g : GroupTuple d K) (y : ι → K) :
    integrate d n (fun t => evaluate (t * g) y P) = eval y (averaged n P) := by
  rw [expand_evaluate P y (fun t => t * g), averaged, map_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul, translate (h a), eval_monomial, smul_eq_mul, mul_comm]

theorem clear_average (hw : IsNonarchimedean w) (hp : p.Prime) (hwp : w p < 1)
    (h : ∀ i, d i+n ≤ B) (h' : ∀ i, d i*n ≤ B)
    {P : OrbitPoly d ι K} (hP : CoeffRegular w n P) :
    IntegralCoeffs w (((p : K) ^ (cost d * Nat.log p B)) • averaged n P) := by
  intro a
  rw [coeff_smul, smul_eq_mul, coeff_averaged]
  exact integrate_bound hw hp hwp h h' (hP a)

private theorem uniform_size (d : I → ℕ) (n : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ m : ℕ, 0 < m →
      (∀ i, d i + m*n ≤ m*e) ∧ (∀ i, d i*(m*n) ≤ m*e) := by
  let S := ∑ i, d i
  have hs (i : I) : d i ≤ S := single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ i)
  refine ⟨S+n+S*n+1, Nat.succ_pos _, fun m hm => ⟨fun i => ?_, fun i => ?_⟩⟩
  · calc
      _ ≤ m * S + m*n := Nat.add_le_add_right ((hs i).trans (Nat.le_mul_of_pos_left S hm)) _
      _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right n (hs i)).trans (by omega))

theorem orbit_constant (hw : IsNonarchimedean w) (hp : p.Prime) (hwp : w p < 1)
    (act : GroupTuple d K → (ι → K) → (ι → K))
    (hact : ∀ g h y, act g (act h y) = act (g*h) y)
    (ha : ∀ i, Lifts w (fun g y => act g y i))
    (x : ι → K)
    (ht : ∀ q : MvPolynomial ι K, IntegralCoeffs w q →
      (∀ g y, eval (act g y) q = eval y q) → w (eval x q) ≤ 1)
    {f : MvPolynomial ι K} (hf : IntegralCoeffs w f)
    {c : K} (hc : ∀ g, eval (act g x) f = c) : w c ≤ 1 := by
  obtain ⟨n, P, hP, he⟩ := Lifts.polynomial hw ha hf
  obtain ⟨e, he', hsize⟩ := uniform_size d n
  apply Polarization.of_log_loss hp (cost d) he'
  intro m hm
  obtain ⟨h, h'⟩ := hsize m hm
  have hPm := hP.pow hw m
  have hq : eval x (averaged (m*n) (P ^ m)) = c ^ m := by
    rw [eval_averaged]
    simp only [map_pow, he, hc, integrate_const]
  rw [← hq, ← smul_eval]
  apply ht _ (clear_average hw hp hwp h h' hPm)
  intro g y
  rw [smul_eval, smul_eval, eval_averaged, ← translate_evaluate hPm g y]
  simp only [map_pow, he, hact]

end CatLib.Frobenius.Reynolds
