/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:52:52 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Gauss
public import CatLib.Modular.WZW.OddOrthogonal.Product
public import CatLib.Models.Ising.Symbols

/-! # Square of the type B anomaly -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType Finset QuadraticPhase Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "L" => Fin n → ℤ
local notation "G" => LevelGroup (T) (K)
local notation "g" => gaussian (T) (K)
local notation "O" => Weight.vacuum (T) (K)
local instance anomalyLevelFintype : Fintype (G) := (T).groupFintype (K)
open AlternatingFourier

theorem root_sign : (-1:ℂ)^(T).positiveCount = (-1:ℂ)^n := by
  let : Fintype (T).PositiveRoot := (T).positiveRootFintype
  have hc : Fintype.card (T).PositiveRoot = (T).positiveCount :=
    @Set.fintypeCard_eq_ncard _ {i | ((T).base ℝ).IsPos i} (T).positiveRootFintype
  have e := vacuum_product hn (K) (fun _ => (-1:ℂ))
  simpa [hc,pow_mul] using e

private theorem odd_squares (m : ℕ) :
    3 * (∑ i ∈ range m, (2*(i:ℝ)+1)^2) = m * (4*(m:ℝ)^2-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

theorem rho_square :
    12*(T).levelForm.form (O).shifted (O).shifted = n*(4*(n:ℝ)^2-1) := by
  rw [Weight.shifted_vacuum]
  let d := (T).dynkinCoordinates (T).weylVector
  have r (l : Fin n) : doubled l d = ((2*(n-1-l.val)+1 : ℕ) : ℤ) := by
    rw [← shift_zero hn]
    simp [position,d,weylVector]
  have e := four_pair hn d d
  have a : (dot d d : ℝ) = ∑ i ∈ range n, (2*(i:ℝ)+1)^2 := by
    rw [dot,Int.cast_sum,← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (Fin.revPerm (n:=n))
    intro i
    rw [r,Int.cast_mul]
    rw [show (Fin.revPerm i).val = n-1-i.val by change n-(i.val+1) = _; omega]
    push_cast
    ring
  rw [a] at e
  have b : pair hn d d = (T).levelForm.form (T).weylVector (T).weylVector := by
    simp [pair,d]
  rw [b] at e
  linarith [odd_squares n]

local notation "R" => Submodule.Quotient.mk (Weight.shifted (O))

theorem rho_phase :
    Ising.ζ^((2*n+1)^2) * g (R) ^ 6 = (-1:ℂ)^n * I^n := by
  have s : (-1:ℂ)^n = (-1:ℂ)^(n^2) := by
    rcases Nat.even_or_odd n with e|e
    · rw [e.neg_pow,one_pow,(e.pow_of_ne_zero (by decide : 2 ≠ 0)).neg_pow,one_pow]
    · rw [e.neg_pow,one_pow,(e.pow).neg_pow,one_pow]
  have r := congrArg Complex.ofReal (rho_square hn)
  rw [Weight.shifted_vacuum] at r
  push_cast at r
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [s,Ising.ζ,gaussian_mk,odd_shift,← exp_nat_mul,← exp_nat_mul,← exp_add]
  conv_rhs =>
    lhs; rw [← exp_pi_mul_I,← exp_nat_mul]
  conv_rhs =>
    rhs; rw [← exp_pi_div_two_mul_I,← exp_nat_mul]
  rw [← exp_add]
  congr 1
  rw [Weight.shifted_vacuum]
  push_cast
  field_simp
  linear_combination 8*r

private theorem scale_sign :
    conj (weylScale (G) (T).positiveCount) =
      (-1:ℂ)^n * weylScale (G) (T).positiveCount := by
  rw [← root_sign hn,weylScale,map_div₀,map_pow,conj_ofReal,← mul_div_assoc,← mul_pow]
  simp

theorem anomaly_phase :
    conj ((T).anomaly (K)) ^ 2 = Ising.ζ^((2*n+1)^2) := by
  let a := (T).anomaly (K)
  have e : conj a = Ising.ζ^((2*n+1)^2) * a := by
    have r : conj (g (R)) * g (R) = 1 := by
      rw [← inv_eq_conj (norm_gaussian _ _ _),inv_mul_cancel₀ (gaussian_ne_zero _ _ _)]
    have c (x : G) : (g x)⁻¹ = conj (g x) := inv_eq_conj (norm_gaussian _ _ _)
    dsimp only [a,anomaly]
    simp_rw [c]
    rw [← map_sum,map_mul,map_mul,map_pow,scale_sign,starRingEnd_self_apply]
    conv_lhs => rw [level_phase]
    calc
      _ = ((-1:ℂ)^n * I^n) * (weylScale (G) (T).positiveCount *
          conj (g (R)) ^ 3 * conj (∑ x, g x)) := by ring
      _ = _ := by
        rw [← rho_phase hn]
        have z : g (R)^6 * conj (g (R))^3 = g (R)^3 := by
          rw [show 6=3+3 by decide,pow_add,mul_assoc,← mul_pow,mul_comm (g (R)),r,one_pow,mul_one]
        linear_combination Ising.ζ^((2*n+1)^2) * weylScale (G) (T).positiveCount *
          conj (∑ x, g x) * z
  change conj a ^ 2 = _
  rw [sq,e,mul_assoc,← e,← inv_eq_conj (show ‖a‖ = 1 from anomaly_norm _ _),
    mul_inv_cancel₀ (anomaly_ne_zero _ _),mul_one]

end CatLib.WZW.TypeB
