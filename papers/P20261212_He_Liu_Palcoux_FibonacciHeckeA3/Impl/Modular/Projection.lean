/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors

/-! # Two independent tests for the middle columns of the exceptional datum

A projection onto the twist-one subspace and the induced-unit vector
give independent tests on columns 3 and 9+10 in ranks 24 and 7.
Only rows 0, 1, 2 are needed to determine the induced-unit candidates.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Modular
open scoped goldenRatio Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem on_twist_one (f : Fin 29 → ℂ) (h : ∀ i, twistExponent i ≠ 0 → f i = 0) :
    ∑ i, f i = ∑ j, f (twistOne j) := by
  have inj : Function.Injective twistOne := by
    change ∀ ⦃i j : Fin 7⦄, twistOne i = twistOne j → i = j
    decide
  symm
  refine (Finset.sum_image (f := f) inj.injOn).symm.trans ?_
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply h
  intro t
  obtain ⟨j,rfl⟩ := (show ∀ i, twistExponent i = 0 → ∃ j, twistOne j = i by decide) i t
  exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

theorem three_rows (v : Fin 29 → ℕ) (unit : v 0 = 1)
    (supp : ∀ i, twistExponent i ≠ 0 → v i = 0)
    (row : ∀ i, i < 3 → ∑ j, (scaledS i j : ℂ) * v (twistOne j) = 60 * (v i : ℂ)) :
    IsFixed v := by
  have coeff (i : Fin 29) (hi : i < 3) :
      (∑ j, (scaledSKey i j).1 * (v (twistOne j) : ℤ)) = 60 * (v i : ℤ) ∧
      (∑ j, (scaledSKey i j).2 * (v (twistOne j) : ℤ)) = 0 := by
    apply GoldenRatio.coeff
    apply Complex.ofReal_injective
    push_cast
    rw [Finset.sum_mul,← Finset.sum_add_distrib,zero_mul,add_zero,← row i hi]
    exact Finset.sum_congr rfl fun j _ => by unfold scaledS; push_cast; ring
  have a := coeff 0 (by decide)
  have b := coeff 1 (by decide)
  have c := coeff 2 (by decide)
  simp [Fin.sum_univ_succ,scaledSKey,twistOne,unit] at a b c
  have peq : v = candidate (v 2) (v 3) := by
    funext i
    by_cases t : twistExponent i = 0
    · rcases (show ∀ i, twistExponent i = 0 →
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 9 ∨ i = 10 by decide) i t with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [candidate,twistExponent] <;> omega
    rw [supp _ t,candidate,ite_eq_right t]
  exact peq.symm ▸ candidate_fixed (a := v 2) (c := v 3) (by omega) (by omega)

/-- The sum of columns 0, 1 and twice column 2. -/
def probe : Fin 29 → ℤ :=
  ![48,48,120,24,-24,0,0,0,0,12,12,12,12,12,12,-12,12,-12,12,0,0,0,0,0,0,0,0,0,0]

def origin (i : Fin 29) : ℤ :=
  (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) + 2 * (if i = 2 then 1 else 0)

def fifth (i : Fin 29) : ℤ := if twistExponent i = 0 then 5 else 0

private theorem probe_keys : ∀ i : Fin 29,
    (scaledSKey i 0).1 + (scaledSKey i 1).1 + 2 * (scaledSKey i 2).1 = probe i ∧
    (scaledSKey i 0).2 + (scaledSKey i 1).2 + 2 * (scaledSKey i 2).2 = 0 := by decide +kernel

theorem probe_value (i : Fin 29) :
    (scaledS i 0 : ℂ) + scaledS i 1 + 2 * scaledS i 2 = (probe i : ℂ) := by
  have f := congrArg (Int.cast (R := ℂ)) (probe_keys i).1
  have g := congrArg (Int.cast (R := ℂ)) (probe_keys i).2
  unfold scaledS
  push_cast at f g
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast]
  have t := congrArg (fun x : ℂ => x * (φ : ℂ)) g
  linear_combination f + t

private theorem projection_keys : ∀ i : Fin 29,
    5 * ∑ j, (scaledSKey i j).1 * probe (twistOne j) =
      60 * (60 * origin i + (fifth i - 1) * probe i) ∧
    ∑ j, (scaledSKey i j).2 * probe (twistOne j) = 0 := by decide +kernel

theorem projection_value (i : Fin 29) :
    5 * ∑ j, (scaledS i j : ℂ) * probe (twistOne j) =
      60 * (60 * (origin i : ℂ) + ((fifth i : ℂ) - 1) * probe i) := by
  have f := congrArg (Int.cast (R := ℂ)) (projection_keys i).1
  have g := congrArg (Int.cast (R := ℂ)) (projection_keys i).2
  push_cast at f g
  rw [← f]
  have t := congrArg (fun x : ℂ => x * (φ : ℂ)) g
  rw [Finset.sum_mul,zero_mul] at t
  congr 1
  conv_rhs => rw [← add_zero (∑ _, _),← t,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold scaledS; push_cast; ring

private theorem probe_order : ∀ i, probe i ≠ 0 → twistExponent i ≠ 0 →
    60 ∣ 5 * twistExponent i ∧ twistExponent i < 60 := by decide +kernel

theorem fifth_filter {z : ℂ} (prim : IsPrimitiveRoot z 60) (i : Fin 29) :
    let t := z ^ twistExponent i
    ((1 + (t^1)⁻¹ + (t^59)⁻¹ + (t^17)⁻¹ + (t^43)⁻¹) * probe i =
      (fifth i : ℂ) * probe i) ∧
    ((t^1 + t^59 + t^53 + t^7) * probe i = ((fifth i : ℂ) - 1) * probe i) := by
  intro t
  by_cases q : probe i = 0
  · simp [q]
  by_cases h : twistExponent i = 0
  · norm_num [t,h,fifth]
  obtain ⟨dvd,lt⟩ := probe_order i q h
  have p : t ^ 5 = 1 := by
    rw [show t = z ^ twistExponent i from rfl,← pow_mul,mul_comm]
    exact (prim.pow_eq_one_iff_dvd _).mpr dvd
  have ne : t ≠ 1 := fun g => h (Nat.eq_zero_of_dvd_of_lt ((prim.pow_eq_one_iff_dvd _).mp g) lt)
  have sum : 1 + t + t^2 + t^3 + t^4 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination p
  have red (n : ℕ) : t ^ n = t ^ (n % 5) := by
    calc
      _ = t ^ (n % 5 + 5 * (n / 5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,p,one_pow,mul_one]
  have u (n : ℕ) (hn : n ≤ 5) : (t^n)⁻¹ = t^(5-n) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add,Nat.add_sub_of_le hn,p]
  rw [red 59,red 17,red 43,red 53,red 7,u 1 (by decide),
    u (59%5) (by decide),u (17%5) (by decide),u (43%5) (by decide)]
  norm_num [fifth,h]
  constructor
  · exact Or.inl (by linear_combination sum)
  · linear_combination (probe i : ℂ) * sum

theorem separate {v : Fin 29 → ℕ} (fixed : IsFixed v)
    (rank : dualRank v = 24 ∨ dualRank v = 7)
    (d : Fin 7 → ℂ) (h0 : d 0 = 0) (h1 : d 1 = 0) (h2 : d 2 = 0) (h4 : d 4 = 0)
    (first : ∑ j, d j * v (twistOne j) = 0)
    (second : ∑ j, d j * probe (twistOne j) = 0) : d 3 = 0 ∧ d 5 + d 6 = 0 := by
  rw [fixed.dualRank_twentyFour_iff,fixed.dualRank_seven_iff] at rank
  simp [Fin.sum_univ_succ,twistOne,probe,h0,h1,h2,h4] at second
  rcases rank with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_succ,twistOne,candidate,twistExponent,h0,h1,h2,h4] at first
  · constructor
    · linear_combination second / 24 - first / 6
    · linear_combination first / 3
  · constructor
    · linear_combination second / 12 - first
    · linear_combination 2 * first - second / 12
  · constructor
    · exact first
    · linear_combination second / 12 - 2 * first

end CatLib.MoritaClassification.Modular
