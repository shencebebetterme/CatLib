/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:46:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeylConvolution

/-! # Conjugation of divided powers by the quantum reflection

For either family of divided powers at the reflecting node, moving the
reflection through a divided power exchanges raising and lowering and
introduces a signed monomial. All orders are treated together, so no
cancellation of quantum factorials is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
open Module Finset
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}
variable {X : WeightModule D} {x : X.obj.V} {a : ι → ℤ} (i : ι)
local notation "q" => (D.param i)
local notation "c" => (-weight (D.param i) (-1))

private theorem weighted_zero (s : Half) (d : ℤ) (n : ℕ) (x : X.obj.V) :
    weighted X i s d n 0 x = c^n • ∑ t ∈ range (cap X i+1), c^t •
      quantumChoose q (n+t) n • block X i s d (n+t) x := by
  rw [weighted, show cap X i+n+1 = n+(cap X i+1) by omega, sum_range_add,
    sum_eq_zero (s := range n), zero_add, smul_sum]
  · refine sum_congr rfl fun t _ => ?_
    rw [zero_add, Int.toNat_natCast, pow_add, smul_smul, smul_smul]
  · intro t ht
    rw [zero_add, Int.toNat_natCast, quantumChoose_eq_zero q (mem_range.mp ht), mul_zero,
      zero_smul]

private theorem weighted_self (s : Half) (d : ℤ) (n : ℕ) (x : X.obj.V) :
    weighted X i s d n d x = ∑ t ∈ range (cap X i+n+1), c^t •
      (if 0 ≤ d-n+t then quantumChoose q (d+t).toNat n • block X i s d t x else 0) := by
  unfold weighted
  refine sum_congr rfl fun t _ => ?_
  split
  · rw [smul_smul]
  · by_cases h : 0 ≤ d+t
    · rw [quantumChoose_eq_zero q (by omega : (d+t).toNat < n), mul_zero, zero_smul, smul_zero]
    · rw [block.eq_def, ite_eq_right h, smul_zero, smul_zero]

private theorem mul_lower (u n : ℕ) (y : X.obj.V) :
    X.obj.ρ (dp D .neg i u) (X.obj.ρ (dp D .neg i n) y) =
      quantumChoose q (u+n) n • X.obj.ρ (dp D .neg i (u+n)) y := by
  rw [← Module.End.mul_apply, ← map_mul, dp_mul, map_smul, LinearMap.smul_apply,
    ← choose_symm q (Nat.le_add_right u n), Nat.add_sub_cancel_left]

private theorem raise_then_reflect (hx : X.IntegralWeight a x) (n : ℕ) :
    weighted X i .pos (a i+n) n 0 x = c^n • operator X i (X.obj.ρ (dp D .pos i n) x) := by
  rw [weighted_zero, operator_sum (hx.shift .pos i n) i .pos le_rfl]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [block.eq_def, block.eq_def, Pi.add_apply, displacement, D.diag,
    show a i + ((n : ℤ) * 2) + t = a i+n+((n+t : ℕ) : ℤ) by omega]
  split
  · dsimp only
    rw [← Module.End.mul_apply (X.obj.ρ (dp D .pos i t)), ← map_mul, dp_mul,
      ← choose_symm q (Nat.le_add_right t n), Nat.add_sub_cancel_left, add_comm t n,
      map_smul X.obj.ρ, LinearMap.smul_apply, map_smul]
  · rw [smul_zero]

private theorem reflect_then_raise (hx : X.IntegralWeight a x) (n : ℕ) :
    weighted X i .neg (a i-n) n 0 x = c^n • X.obj.ρ (dp D .pos i n) (operator X i x) := by
  rw [weighted_zero, operator_sum hx i .neg le_rfl, map_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, block.eq_def, block.eq_def,
    show a i-n+((n+t : ℕ) : ℤ) = a i+t by omega]
  split
  · dsimp only
    rw [← Module.End.mul_apply (X.obj.ρ (dp D .pos i n)), ← map_mul, dp_mul,
      map_smul X.obj.ρ, LinearMap.smul_apply]
  · rw [smul_zero, map_zero]

private theorem reflect_then_lower (hx : X.IntegralWeight a x) (n : ℕ) :
    weighted X i .pos (a i+n) n (a i+n) x = X.obj.ρ (dp D .neg i n) (operator X i x) := by
  rw [weighted_self, operator_sum hx i .pos (Nat.le_add_right _ n), map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, add_sub_cancel_right, block.eq_def, block.eq_def]
  by_cases h : 0 ≤ a i+t
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
    dsimp only
    rw [← Module.End.mul_apply (X.obj.ρ (dp D .neg i n)), ← map_mul, dp_mul,
      show n+(a i+t).toNat = (a i+n+t).toNat by omega, map_smul X.obj.ρ, LinearMap.smul_apply]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

private theorem lower_then_reflect (hx : X.IntegralWeight a x) (n : ℕ) :
    weighted X i .neg (a i-n) n (a i-n) x = operator X i (X.obj.ρ (dp D .neg i n) x) := by
  rw [weighted_self, operator_sum (hx.shift .neg i n) i .neg (Nat.le_add_right _ n)]
  refine sum_congr rfl fun t _ => ?_
  rw [block.eq_def, block.eq_def, Pi.add_apply, displacement, D.diag,
    show a i + ((n : ℤ) * -2) + t = a i-n-n+t by omega]
  by_cases h : 0 ≤ a i-n-n+t
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega)]
    dsimp only
    rw [mul_lower, show (a i-n-n+t).toNat + n = (a i-n+t).toNat by omega, map_smul]
  · rw [ite_eq_right h, ite_eq_right h]

theorem translated_pos (hx : X.IntegralWeight a x) (n : ℕ) :
    translated X i .pos (a i-n) n x = X.obj.ρ (dp D .pos i n) (operator X i x) := by
  have e := weighted_eq (i := i) hx .neg (a i-n) n rfl 0 (Or.inl rfl)
  rw [sub_zero, reflect_then_raise i hx] at e
  exact ((smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _)))) e).symm

theorem translated_neg (hx : X.IntegralWeight a x) (n : ℕ) :
    translated X i .neg (a i+n) n x =
      (-weight q (1+a i+n))^n • X.obj.ρ (dp D .neg i n) (operator X i x) := by
  rw [← reflect_then_lower i hx, weighted_eq hx .pos _ _ rfl _ (Or.inr rfl),
    smul_smul, ← mul_pow, neg_mul_neg, ← weight_add,
    show 1+a i+n+(-1-(a i+n)) = 0 by omega, weight_zero, one_pow, one_smul]
  rfl

/-- Reflection conjugates each raising divided power into a lowering
divided power with the indicated signed torus factor. -/
theorem conjugate_pos (hx : X.IntegralWeight a x) (n : ℕ) :
    operator X i (X.obj.ρ (dp D .pos i n) x) =
      (-weight q (1+a i+n))^n • X.obj.ρ (dp D .neg i n) (operator X i x) := by
  have e := weighted_eq (i := i) hx .pos (a i+n) n rfl 0 (Or.inl rfl)
  rw [sub_zero, raise_then_reflect i hx] at e
  rw [smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.mpr (Units.ne_zero _))) |>.eq_iff] at e
  rw [e, flip, translated_neg i hx]

/-- Reflection conjugates each lowering divided power into a raising
divided power, including orders beyond the first vanishing factorial. -/
theorem conjugate_neg (hx : X.IntegralWeight a x) (n : ℕ) :
    operator X i (X.obj.ρ (dp D .neg i n) x) =
      (-weight q (-1-a i+n))^n • X.obj.ρ (dp D .pos i n) (operator X i x) := by
  rw [← lower_then_reflect i hx, weighted_eq hx .neg _ _ rfl _ (Or.inr rfl),
    show -1-(a i-n) = -1-a i+n by omega, flip, translated_pos i hx]

/-- Every vector on a highest string is reflected to its complementary
divided power. This also determines the normalization on interior vectors. -/
theorem string (hx : X.HighestAt i a x) {m : ℕ} (hm : a i = m) {r : ℕ} (hr : r ≤ m) :
    operator X i (X.obj.ρ (dp D .neg i r) x) =
      (-weight q (-1-(m : ℤ)+r))^r • X.obj.ρ (dp D .neg i (m-r)) x := by
  rw [conjugate_neg i hx.toIntegralWeight, highest hx hm, hx.reverse hm hr, hm]

variable (hX : X.HasIntegralWeights)

/-- It suffices to verify conjugation on homogeneous inputs. -/
theorem conj_eq {f g : Module.End k X.obj.V}
    (h : ∀ a x, X.IntegralWeight a x → operator X i (f x) = g (operator X i x)) :
    (equiv X i hX).conj f = g := by
  have e : operator X i * f = g * operator X i :=
    X.p.basis.ext fun j => h (X.p.degree j) _ (hX _ _ (by simp))
  ext y
  obtain ⟨x,rfl⟩ := (equiv X i hX).surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun e x

theorem conj_pos (n : ℕ) :
    (equiv X i hX).conj (X.obj.ρ (dp D .pos i n)) =
      (-weight q (1+n))^n •
        X.obj.ρ (dp D .neg i n * specialize D (torusInv D i)^n) := by
  apply conj_eq
  intro a x hx
  rw [conjugate_pos i hx, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
    eigen_pow _ ((X.hasWeight_of_proj (reflected i hx.proj)).torusInv_apply i),
    reflectedDegree_self, neg_neg, map_smul, smul_smul, ← mul_pow, neg_mul,
    ← weight_add, show 1+(n : ℤ)+a i = 1+a i+n by omega]

theorem conj_neg (n : ℕ) :
    (equiv X i hX).conj (X.obj.ρ (dp D .neg i n)) =
      (-weight q (-1+n))^n •
        X.obj.ρ (dp D .pos i n * specialize D (torus D i)^n) := by
  apply conj_eq
  intro a x hx
  rw [conjugate_neg i hx, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
    eigen_pow _ (X.hasWeight_of_proj (reflected i hx.proj) i),
    reflectedDegree_self, map_smul, smul_smul, ← mul_pow, neg_mul,
    ← weight_add, show -1+(n : ℤ)+ -a i = -1-a i+n by omega]

theorem conj_torus :
    (equiv X i hX).conj (X.obj.ρ (specialize D (torus D i))) =
      X.obj.ρ (specialize D (torusInv D i)) := by
  apply conj_eq
  intro a x hx
  rw [X.hasWeight_of_proj hx.proj, map_smul,
    (X.hasWeight_of_proj (reflected i hx.proj)).torusInv_apply, reflectedDegree_self, neg_neg]

theorem conj_torusInv :
    (equiv X i hX).conj (X.obj.ρ (specialize D (torusInv D i))) =
      X.obj.ρ (specialize D (torus D i)) := by
  apply conj_eq
  intro a x hx
  rw [(X.hasWeight_of_proj hx.proj).torusInv_apply, map_smul,
    X.hasWeight_of_proj (reflected i hx.proj), reflectedDegree_self]

private theorem off_diagonal (j : ι) (hij : i ≠ j) (m : ℤ) :
    weight q (-m) ^ D.mult i j = weight (D.param j) (m * D.A j i) := by
  unfold weight Datum.param
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
    show -m*(D.mult i j : ℤ) = m*D.A i j by rw [← D.neg_mult hij]; ring,
    ← zpow_natCast, ← zpow_natCast D.q (D.d j), ← zpow_mul, ← zpow_mul,
    mul_left_comm (D.d i : ℤ), D.symm, mul_left_comm (D.d j : ℤ)]

theorem conj_torus_of_ne (j : ι) (hij : i ≠ j) :
    (equiv X i hX).conj (X.obj.ρ (specialize D (torus D j))) =
      X.obj.ρ (specialize D (torus D j) * specialize D (torus D i)^D.mult i j) := by
  apply conj_eq
  intro a x hx
  have hw := X.hasWeight_of_proj (reflected i hx.proj)
  rw [X.hasWeight_of_proj hx.proj, map_smul, map_mul, Module.End.mul_apply,
    eigen_pow _ (hw i), reflectedDegree_self, off_diagonal i j hij, map_smul, hw j,
    reflectedDegree, smul_smul, ← weight_add, add_sub_cancel]

theorem conj_torusInv_of_ne (j : ι) (hij : i ≠ j) :
    (equiv X i hX).conj (X.obj.ρ (specialize D (torusInv D j))) =
      X.obj.ρ (specialize D (torusInv D j) * specialize D (torusInv D i)^D.mult i j) := by
  apply conj_eq
  intro a x hx
  have hw := (X.hasWeight_of_proj (reflected i hx.proj)).torusInv_apply
  rw [(X.hasWeight_of_proj hx.proj).torusInv_apply, map_smul, map_mul, Module.End.mul_apply,
    eigen_pow _ (hw i), reflectedDegree_self, neg_neg, ← neg_neg (a i), off_diagonal i j hij,
    map_smul, hw j, reflectedDegree, smul_smul, ← weight_add,
    show -a i * D.A j i + -(a j - a i * D.A j i) = -a j by ring]

end CatLib.QuantumGroup.Lusztig.WeightModule.Weyl
