/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:09:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HigherSerre
public import CatLib.HopfAlgebra.Quantum.ReverseAdjoint

/-! # Transferring divided powers across a single edge

For two nodes joined by a single bond, the braided bracket of their
generators commutes up to a scalar with each generator. Hence the top
adjoint of one generator on a power of the other is an ordinary power
of the bracket times a quantum factorial. In the opposite algebra this
computes the reversed adjoint. We cancel the factorials only on the
generic fiber before descending the equality to the specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Finset MulOpposite
set_option backward.isDefEq.respectTransparency false

namespace SingleEdge
variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (q : kˣ) (x y z : R)

theorem left (h : serre q 1 x y = 0) :
    x * bracket (weight q 1) x y = weight q (-1) • (bracket (weight q 1) x y * x) := by
  have e := (serre_inv q x y 1).trans h
  rw [serre, adString_succ, adString_succ, adString_zero, Nat.cast_one, Nat.cast_zero, mul_zero,
    add_zero, weight_inv, weight_inv, neg_neg, show -(-1+2*1 : ℤ) = -1 by decide] at e
  exact sub_eq_zero.mp e

theorem right (h : serre q 1 y x = 0) :
    bracket (weight q 1) x y * y = weight q (-1) • (y * bracket (weight q 1) x y) := by
  rw [← sub_eq_zero, ← h, serre, adString_succ, adString_succ, adString_zero, Nat.cast_one,
    Nat.cast_zero, mul_zero, add_zero, show (-1+2*1 : ℤ) = 1 by decide]
  simp only [bracket, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
    ← weight_add, add_neg_cancel, neg_add_cancel, weight_zero, one_smul, mul_assoc]
  abel

private theorem step (h₁ : quantumInteger k q 1 = 1)
    (h : bracket (weight q 1) x y = z) (hy : z*y = weight q (-1) • (y*z)) (n : ℕ) :
    bracket (weight q ((n+1 : ℕ) : ℤ)) x (y^(n+1)) =
      quantumInteger k q (n+1 : ℕ) • (y^n*z) := by
  induction n with
  | zero => simp [h,h₁]
  | succ n ih =>
    have e (u : R) (a : ℤ) : bracket (weight q (a+1)) x (u*y) =
        bracket (weight q a) x u * y + weight q a • (u*z) := by
      rw [← h]
      simp only [bracket, weight_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, mul_assoc]
      abel
    rw [Nat.cast_succ (n+1), pow_succ y (n+1), e, ih, smul_mul_assoc, mul_assoc, hy,
      mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← add_smul, quantumInteger_add, h₁,
      mul_one, mul_comm (quantumInteger _ _ _)]

private theorem push_through (hx : x*z = weight q (-1) • (z*x)) (a : ℤ) (n : ℕ) :
    adString q⁻¹ (a+1) x (y*z) n = adString q⁻¹ a x y n * z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adString_succ, ih, adString_succ, bracket, bracket, sub_mul, smul_mul_assoc,
      mul_assoc x, mul_assoc _ z x, mul_assoc _ x z, hx,
      mul_smul_comm, smul_smul, weight_inv, weight_inv, ← weight_add,
      show -(a+1+2*n) = -(a+2*n)+ -1 by omega]

/-- The top adjoint of a power along a single edge. -/
theorem top (h₁ : quantumInteger k q 1 = 1) (h : bracket (weight q 1) x y = z)
    (hx : x*z = weight q (-1) • (z*x)) (hy : z*y = weight q (-1) • (y*z)) (n : ℕ) :
    adString q⁻¹ (-(n : ℤ)) x (y^n) n = quantumFactorial q n • z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e (u : R) : adString q⁻¹ (-((n+1 : ℕ) : ℤ)) x u (n+1) =
        adString q⁻¹ (-(n : ℤ)+1) x (bracket (weight q ((n+1 : ℕ) : ℤ)) x u) n := by
      suffices g : ∀ (a : ℤ) (r : ℕ), adString q⁻¹ a x u (r+1) =
          adString q⁻¹ (a+2) x (bracket (weight q (-a)) x u) r by
        rw [g, neg_neg, show -((n+1 : ℕ) : ℤ)+2 = -(n : ℤ)+1 by omega]
      intro a r
      induction r with
      | zero => simp [adString_succ, weight_inv]
      | succ r ih =>
        rw [adString_succ, ih, adString_succ, Nat.cast_succ,
          show a + 2*((r : ℤ)+1) = a+2+2*r by ring]
    have es (u : R) (c : k) : adString q⁻¹ (-(n : ℤ)+1) x (c • u) n =
        c • adString q⁻¹ (-(n : ℤ)+1) x u n := by
      simpa using adString_smul q⁻¹ (-(n : ℤ)+1) x u 1 c n
    rw [e, step q x y z h₁ h hy, es, push_through q x _ z hx, ih, smul_mul_assoc, smul_smul,
      quantumFactorial_succ, mul_comm (quantumInteger _ _ _), pow_succ]

theorem divided_top (u v : ℕ → R) (hu : ∀ n, x^n = quantumFactorial q n • u n)
    (hv : ∀ n, y^n = quantumFactorial q n • v n)
    (h₁ : quantumInteger k q 1 = 1) (h : bracket (weight q 1) x y = z)
    (hx : x*z = weight q (-1) • (z*x)) (hy : z*y = weight q (-1) • (y*z))
    (n : ℕ) (hn : quantumFactorial q n ≠ 0) :
    quantumFactorial q n •
      (∑ b ∈ range (n+1), (-weight q 1)^b • (u (n-b) * v n * u b)) = z^n := by
  have e := top q x y z h₁ h hx hy n
  have es (c : k) : adString q⁻¹ (-(n : ℤ)) x (c • v n) n =
      c • adString q⁻¹ (-(n : ℤ)) x (v n) n := by
    simpa using adString_smul q⁻¹ (-(n : ℤ)) x (v n) 1 c n
  rw [hv, es] at e
  rw [← smul_right_injective _ hn e, adString_inv, adString_expansion, Finset.smul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
  have he : stringCoeff q (-(-(n : ℤ)) - 2 * ((n : ℤ) - 1)) n b =
      (-weight q 1)^b * quantumChoose q n b := by
    rw [stringCoeff, weight_eq, weight_eq,
      show (b : ℤ) * (-(-(n : ℤ)) - 2 * ((n : ℤ) - 1) + n - 1) = b by ring,
      zpow_natCast, zpow_one, neg_pow (q : k)]
  rw [he, hu, hu, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
  apply congrArg (· • (u (n-b) * v n * u b))
  rw [mul_assoc, mul_assoc,
    mul_comm (quantumFactorial _ (_-b)), quantumChoose_mul_factorials _ _ b hb', mul_comm]

theorem transfer (u v : ℕ → R) (hu : ∀ n, x^n = quantumFactorial q n • u n)
    (hv : ∀ n, y^n = quantumFactorial q n • v n)
    (h₁ : quantumInteger k q 1 = 1) (hx : serre q 1 x y = 0) (hy : serre q 1 y x = 0)
    (n : ℕ) (hn : quantumFactorial q n ≠ 0) :
    ∑ b ∈ range (n+1), (-weight q 1)^b • (u (n-b) * v n * u b) =
      ∑ b ∈ range (n+1), (-weight q 1)^b • (v b * u n * v (n-b)) := by
  let z := bracket (weight q 1) x y
  have a := left q x y hx
  have b := right q x y hy
  have e := divided_top q x y z u v hu hv h₁ rfl a b n hn
  have e' := divided_top q (op y) (op x) (op z) (op ∘ v) (op ∘ u)
    (fun t => by simp [← op_pow, hv]) (fun t => by simp [← op_pow, hu]) h₁
    (by simp [z, bracket]) (by simpa [z] using congrArg op b)
    (by simpa [z] using congrArg op a) n hn
  have w := congrArg unop e'
  simp only [unop_smul, Finset.unop_sum, unop_mul, Function.comp_apply, unop_op, unop_pow,
    ← mul_assoc] at w
  exact smul_right_injective _ hn (e.trans w.symm)

end SingleEdge

namespace Lusztig
open LaurentPolynomial (T)
variable {k ι : Type} [Field k] (D : Datum k ι) (s : Half) {i j : ι}

private theorem edge_serre (hi : D.A i j = -1) :
    serre ((generic D).param i) 1 (root D s i) (root D s j) = 0 := by
  have ne : i ≠ j := by
    rintro rfl
    rw [D.diag] at hi
    contradiction
  have hm : (generic D).mult i j = 1 := by
    change (-D.A i j).toNat = 1
    rw [hi]; rfl
  rw [← hm]
  cases s
  · exact serre_E (generic D) ne
  · exact serre_F (generic D) ne

private theorem edge_pow (i : ι) (n : ℕ) :
    root D s i ^ n = quantumFactorial ((generic D).param i) n • divided D s i n := by
  rw [divided]
  exact (smul_inv_smul₀ (factorial_ne_zero (D.pos i) n) _).symm

/-- Along a single edge both orderings of the divided bracket coincide in the Laurent form. -/
theorem integral_singleEdgeAdjoint (hi : D.A i j = -1) (hj : D.A j i = -1) (n : ℕ) :
    ∑ b ∈ range (n+1), (-(T (D.d j * (1 : ℤ)) : Coeff))^b •
      (power D s j (n-b) * power D s i n * power D s j b) =
    ∑ b ∈ range (n+1), (-(T (D.d i * (1 : ℤ)) : Coeff))^b •
      (power D s i b * power D s j n * power D s i (n-b)) := by
  have hd : D.d i = D.d j := by
    have e := D.symm i j
    rw [hi,hj] at e
    omega
  have hq : (generic D).param i = (generic D).param j := congrArg (v ^ ·) hd
  have hx := edge_serre D s hj
  have hy := edge_serre D s hi
  have hp := edge_pow D s i
  rw [hq] at hy
  simp only [hq] at hp
  have e := SingleEdge.transfer ((generic D).param j) (root D s j) (root D s i)
    (divided D s j) (divided D s i) (edge_pow D s j) hp
    (quantumInteger_one (generic D) j) hx hy n (factorial_ne_zero (D.pos j) n)
  apply (show Function.Injective (integral D).val from Subtype.val_injective)
  rw [map_sum, map_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun b _ => ?_
    rw [map_smul, map_mul, map_mul, ← IsScalarTower.algebraMap_smul Frac,
      map_pow, map_neg, map_local_weight _ _ generic_weight]
    rfl
  · symm
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, map_mul, map_mul, ← IsScalarTower.algebraMap_smul Frac,
      map_pow, map_neg, map_local_weight _ _ generic_weight, hd]
    rfl

/-- The two divided adjoint descriptions of the root on a single bond agree
after any specialization, even if the order is singular. -/
theorem singleEdgeAdjoint (hi : D.A i j = -1) (hj : D.A j i = -1) (n : ℕ) :
    higherAdjoint D s j n (dp D s i n) n = reverseAdjoint D s i n (dp D s j n) n := by
  have e := congrArg (specialize D) (integral_singleEdgeAdjoint D s hi hj n)
  simpa only [map_sum, specialize_smul, map_mul, map_pow, map_neg,
    map_local_weight _ _ (eval_weight _), higherAdjoint, reverseAdjoint,
    dp, Datum.param, sub_self, zero_add] using e

end Lusztig
end CatLib.QuantumGroup
