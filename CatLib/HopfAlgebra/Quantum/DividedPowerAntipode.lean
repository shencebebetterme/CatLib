/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:04:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerBialgebra

/-! # Integral and specialized antipodes

The generic antipode on each divided power is a product of the same
divided power, a torus power and a signed Laurent monomial. It thus
restricts to the integral form and specializes in any characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial TensorProduct HopfAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "V" => U (generic D)
local notation "S" => Specialized D

private theorem neg_product_pow {A : Type*} [Ring A] [Algebra k A] (q : kˣ) (x y : A)
    (h : y*x = weight q (-2) • (x*y)) (n : ℕ) :
    (-(x*y))^n = ((-1 : k)^n * weight q (-(n : ℤ)*(n-1))) • (x^n * y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, neg_mul (x*y), mul_assoc x y, ← mul_assoc y,
      QuantumPlane.commute_pow q x y h, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc x, ← mul_assoc x (x^n), ← pow_succ', mul_assoc (x^(n+1)), ← pow_succ',
      ← neg_smul, smul_smul, mul_neg, mul_assoc, ← weight_add, pow_succ (-1 : k), mul_neg_one,
      neg_mul ((-1 : k)^n)]
    push_cast
    rw [show -(n : ℤ)*(n-1) + -2*n = -((n : ℤ)+1)*(n+1-1) by ring]

private theorem antipode_pow (x : V) (n : ℕ) :
    antipode Frac (x ^ n) = antipode Frac x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, antipode_mul_antidistrib, ih, pow_succ']

theorem generic_antipode_pos (i : ι) (n : ℕ) :
    antipode Frac (divided D .pos i n) =
      ((-1 : Coeff)^n * T (D.d i * (-(n : ℤ)*(n-1)))) •
        (divided D .pos i n * Kinv (generic D) i ^ n) := by
  let u := (generic D).param i
  have h : Kinv (generic D) i * E (generic D) i =
      weight u (-2) • (E (generic D) i * Kinv (generic D) i) := by
    rw [Kinv_mul_E, Datum.w_inv, (generic D).diag, weight_inv]
  rw [divided, root, map_smul, antipode_pow, E, antipode_gen, antipodeValue,
    neg_product_pow u _ _ h, ← IsScalarTower.algebraMap_smul Frac (_ * _ : Coeff), map_mul, map_pow, map_neg,
    map_one, map_local_weight _ _ generic_weight, smul_mul_assoc, smul_comm]
  rfl

theorem generic_antipode_neg (i : ι) (n : ℕ) :
    antipode Frac (divided D .neg i n) =
      ((-1 : Coeff)^n * T (D.d i * -(-(n : ℤ)*(n-1)))) •
        (K (generic D) i ^ n * divided D .neg i n) := by
  let u := (generic D).param i
  have h : F (generic D) i * K (generic D) i =
      weight u⁻¹ (-2) • (K (generic D) i * F (generic D) i) := by
    rw [K_mul_F, weight_inv, neg_neg, Datum.w, (generic D).diag]
    exact (smul_inv_smul₀ (show weight u 2 ≠ 0 from Units.ne_zero _) _).symm
  rw [divided, root, map_smul, antipode_pow, F, antipode_gen, antipodeValue,
    neg_product_pow u⁻¹ _ _ h, weight_inv, ← IsScalarTower.algebraMap_smul Frac (_ * _ : Coeff), map_mul,
    map_pow, map_neg, map_one, map_local_weight _ _ generic_weight, mul_smul_comm, smul_comm]
  rfl

theorem antipode_integral (x : integral D) : antipode Frac x.val ∈ integral D := by
  obtain ⟨x,hx⟩ := x
  change antipode Frac x ∈ integral D
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨s,i,n,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · cases s with
      | pos =>
        rw [generic_antipode_pos]
        exact (integral D).smul_mem ((integral D).mul_mem (power D .pos i n).property
          ((integral D).pow_mem (torusInv D i).property n)) _
      | neg =>
        rw [generic_antipode_neg]
        exact (integral D).smul_mem ((integral D).mul_mem
          ((integral D).pow_mem (torus D i).property n) (power D .neg i n).property) _
    · rw [K, antipode_gen]
      exact (torusInv D i).property
    · rw [Kinv, antipode_gen]
      exact (torus D i).property
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul Frac, map_smul,
      antipode_one, IsScalarTower.algebraMap_smul]
    exact (integral D).smul_mem (integral D).one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact (integral D).add_mem hx hy
  | mul x y _ _ hx hy => rw [antipode_mul_antidistrib]; exact (integral D).mul_mem hy hx

/-- Restrict the generic antipode to the integral form. -/
def integralAntipode : integral D →ₗ[Coeff] integral D where
  toFun x := ⟨antipode Frac x.val, antipode_integral D x⟩
  map_add' x y := Subtype.ext (map_add (antipode Frac) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul ((antipode Frac : V →ₗ[Frac] V).restrictScalars Coeff)
    c x.val)

/-- Specialize the integral antipode by linear base change. -/
def specializedAntipode : S →ₗ[k] S :=
  letI := (eval D.q).toAlgebra
  (integralAntipode D).baseChange k

theorem specializedAntipode_apply (x : integral D) :
    specializedAntipode D (specialize D x) = specialize D (integralAntipode D x) := by
  let := (eval D.q).toAlgebra
  exact LinearMap.baseChange_tmul (integralAntipode D) (1 : k) x

end CatLib.QuantumGroup.Lusztig
