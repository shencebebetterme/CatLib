/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Delta

/-! # Ordinary and twist-weighted products with the last column difference

With `r = 2φ - 1` the scale factor `15 / r` has square 45.
The ordinary product is then a difference of two Kronecker deltas.
The inverse twist insertion computes the same product from the braid
identity using only the twist-one labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Modular.Datum
open scoped goldenRatio ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable (a : Datum)
local notation "r" => (2 * (φ : ℂ) - 1)
local notation "c" => ((15 : ℂ) / r)

private theorem scale : c = 3 * r := by
  have e : (φ : ℂ)^2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  have t : r^2 = 5 := by linear_combination 4 * e
  have nz : r ≠ 0 := fun h => by rw [h] at t; norm_num at t
  exact (div_eq_iff nz).mpr (by linear_combination -3 * t)

private theorem value (i : Label) :
    a.delta i * c = 45 * (a.S i 9 - a.S i 10) := by
  rw [scale]
  linear_combination 3 * a.delta_mul i

private theorem real_value (i : Label) :
    a.delta i * c = 45 * (conj (a.S i 9) - conj (a.S i 10)) := by
  have t := congrArg conj (a.value i)
  obtain ⟨n,h⟩ := a.delta_int i
  rw [h,map_mul,map_intCast,map_div₀,map_ofNat,map_sub,map_mul,map_ofNat,Complex.conj_ofReal,
    map_one,map_mul,map_ofNat,map_sub] at t
  rw [h]
  exact t

private theorem ordinary (j : Label) :
    ∑ i, a.delta i * (c * a.S i j) =
      45 * ((if (9 : Label) = j then 1 else 0) - (if (10 : Label) = j then 1 else 0) : ℂ) := by
  rw [← a.orth,← a.orth,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,a.real_value]; ring

private theorem twisted (j : Label) (hj : a.t j = 1) :
    ∑ i, (a.t i)⁻¹ * (a.delta i * (c * a.S i j)) = 3 * a.delta j * r := by
  have x : a.t 9 = 1 := (a.twist_one _).mpr rfl
  have y : a.t 10 = 1 := (a.twist_one _).mpr rfl
  calc
    _ = 45 * ((∑ i, a.S 9 i * (a.t i)⁻¹ * a.S i j) -
          ∑ i, a.S 10 i * (a.t i)⁻¹ * a.S i j) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc (a.delta i),a.value,a.symm 9 i,a.symm 10 i]
      ring
    _ = _ := by
      rw [a.braid,a.braid,x,y,hj,a.symm 9 j,a.symm 10 j]
      linear_combination -3 * a.delta_mul j

/-- Both moments against the scaled difference `15 / (2φ - 1) • (Sⱼ - Sₖ)`. -/
theorem cross (j k : Label) (hj : a.t j = 1) (hk : a.t k = 1) :
    (∑ i, a.delta i * (c * (a.S i j - a.S i k))) =
      45 * ((if (9 : Label) = j then 1 else 0) - (if (9 : Label) = k then 1 else 0) -
        (if (10 : Label) = j then 1 else 0) + (if (10 : Label) = k then 1 else 0) : ℂ) ∧
    (∑ i, (a.t i)⁻¹ * (a.delta i * (c * (a.S i j - a.S i k)))) =
      (3 * (a.delta j - a.delta k)) * r := by
  simp only [mul_sub,Finset.sum_sub_distrib,a.ordinary,a.twisted j hj,a.twisted k hk]
  constructor <;> ring

end CatLib.MoritaClassification.Modular.Datum
