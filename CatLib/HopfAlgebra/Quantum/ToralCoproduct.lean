/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:48:56 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningIntegral
public import CatLib.HopfAlgebra.Quantum.DividedPowerSpecialization

/-! # Coproduct of the shifted toral binomials

Split the shifts between the two factors before specialization. The
two terms of the coproduct recurrence carry the complementary powers
of the quantum parameter in the quantum integer addition formula.
No quantum integer is cancelled in the specialized algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Finset TensorProduct Algebra.TensorProduct
open LaurentPolynomial (T)
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι) (i : ι)

namespace ToralCoproduct
local notation "P" => fun c : ℤ => weight (D.param i) c • K D i
local notation "N" => fun c : ℤ => weight (D.param i) (-c) • Kinv D i

theorem cartan_coproduct (a b : ℤ) :
    coproduct D (cartanFactor D i (a+b)) =
      cartanFactor D i a ⊗ₜ[k] ((N) b) + ((P) a) ⊗ₜ[k] cartanFactor D i b := by
  simp only [cartanFactor, map_smul, map_sub, K, Kinv, coproduct_gen, delta, sub_tmul, tmul_sub,
    ← smul_tmul', tmul_smul, smul_smul, weight_add, neg_add]
  module

private theorem comm_pos (a b : ℤ) :
    Commute (cartanFactor D i a) ((P) b) := by
  have e : Commute (Kinv D i) (K D i) := by rw [Commute, SemiconjBy, Kinv_mul_K, K_mul_Kinv]
  exact ((Commute.sub_left ((Commute.refl _).smul_left _) (e.smul_left _)).smul_left _).smul_right _

private theorem comm_neg (a b : ℤ) :
    Commute (cartanFactor D i a) ((N) b) := by
  have e : Commute (K D i) (Kinv D i) := by rw [Commute, SemiconjBy, K_mul_Kinv, Kinv_mul_K]
  exact ((Commute.sub_left (e.smul_left _) ((Commute.refl _).smul_left _)).smul_left _).smul_right _

local notation "G" => generic D
local notation "W" => weight (Datum.param (generic D) i)
local notation "Q" => quantumInteger Frac (Datum.param (generic D) i)
local notation "V" => U (generic D)
local notation "H" => cartanFactor (generic D) i
local notation "B" => genericBinomial D i
variable (a b : ℤ)
local notation "L₀" => W a • K (generic D) i
local notation "R₀" => W (-b) • Kinv (generic D) i

/-- The term with order `r` in the first variable and order `s` in the second. -/
def term (r s : ℕ) : V ⊗[Frac] V :=
  ((L₀)^s * B a r) ⊗ₜ[Frac] ((R₀)^r * B b s)

private theorem step (r s : ℕ) :
    coproduct G (H (a+b-((r+s : ℕ) : ℤ))) * term D i a b r s =
      (W s * Q (r+1 : ℕ)) • term D i a b (r+1) s +
      (W (-(r : ℤ)) * Q (s+1 : ℕ)) • term D i a b r (s+1) := by
  have hp : W (a-r) • K G i = W (-(r : ℤ)) • (L₀) := by
    rw [smul_smul, ← weight_add, show -(r : ℤ)+a = a-r by omega]
  have hn : W (-(b-s)) • Kinv G i = W s • (R₀) := by
    rw [smul_smul, ← weight_add, show (s : ℤ)+ -b = -(b-s) by omega]
  rw [show a+b-((r+s : ℕ) : ℤ) = a-r+(b-s) by omega, cartan_coproduct]
  dsimp only
  rw [hp, hn,
    add_mul, term, tmul_mul_tmul, tmul_mul_tmul, smul_mul_assoc (W s) (R₀),
    smul_mul_assoc (W (-(r : ℤ))) (L₀),
    ← mul_assoc (H _), ((comm_pos G i (a-r) a).pow_right s).eq, mul_assoc, ← genericBinomial_last,
    ← mul_assoc (H _), ((comm_neg G i (b-s) b).pow_right r).eq, mul_assoc (R₀ ^ r),
    ← genericBinomial_last, mul_smul_comm, mul_smul_comm, ← mul_assoc (L₀), ← mul_assoc (R₀),
    ← pow_succ', ← pow_succ', tmul_smul, ← smul_tmul', ← smul_tmul', tmul_smul,
    smul_smul, smul_smul]
  rfl

theorem delta_generic (n : ℕ) :
    coproduct G (B (a+b) n) =
      ∑ p ∈ antidiagonal n, term D i a b p.1 p.2 := by
  induction n with
  | zero =>
    simp only [genericBinomial_zero, map_one, Nat.antidiagonal_zero, sum_singleton, term,
      pow_zero, one_mul]
    rfl
  | succ n ih =>
    apply smul_right_injective _ (show Q (n+1 : ℕ) ≠ 0 from integer_ne_zero (D.pos i) (Nat.succ_pos _))
    dsimp only
    rw [← map_smul, genericBinomial_last, map_mul, ih, Finset.mul_sum, Finset.smul_sum]
    let x := fun p : ℕ × ℕ => (W p.2 * Q p.1) • term D i a b p.1 p.2
    let y := fun p : ℕ × ℕ => (W (-(p.1 : ℤ)) * Q p.2) • term D i a b p.1 p.2
    calc
      _ = ∑ p ∈ antidiagonal n, (x (p.1+1,p.2) + y (p.1,p.2+1)) := by
        apply sum_congr rfl
        rintro ⟨r,s⟩ h
        rw [← mem_antidiagonal.mp h]
        exact step D i a b r s
      _ = (∑ p ∈ antidiagonal (n+1), x p) + ∑ p ∈ antidiagonal (n+1), y p := by
        rw [sum_add_distrib, Nat.sum_antidiagonal_succ (f := x),
          Nat.sum_antidiagonal_succ' (f := y)]
        simp [x, y, quantumInteger]
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        rintro ⟨r,s⟩ h
        have e : (n+1 : ℕ) = s+r := (mem_antidiagonal.mp h).symm.trans (Nat.add_comm r s)
        dsimp only [x, y]
        rw [← add_smul, e, Nat.cast_add, quantumInteger_add, add_comm]

/-- A lift of each summand to the integral tensor square. -/
def liftTerm (r s : ℕ) : integral D ⊗[Coeff] integral D :=
  (((T (D.d i * a) : Coeff) • torus D i)^s * integralBinomial D i a r) ⊗ₜ[Coeff]
    (((T (D.d i * -b) : Coeff) • torusInv D i)^r * integralBinomial D i b s)

theorem tensorMap_liftTerm (r s : ℕ) :
    tensorMap D (liftTerm D i a b r s) = term D i a b r s := by
  simp only [liftTerm, tensorMap_tmul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_smul,
    ← IsScalarTower.algebraMap_smul Frac (R := Coeff), map_local_weight _ _ generic_weight]
  rfl

end ToralCoproduct

open ToralCoproduct

/-- The two shifts are independent. In particular they may be chosen
to normalize the toral characters of two given homogeneous vectors. -/
theorem coproduct_toralBinomial [CharZero k] (a b : ℤ) (n : ℕ) :
    specializedCoproduct D (toralBinomial D i (a+b) n) =
      ∑ p ∈ antidiagonal n,
        (((weight (D.param i) a • specialize D (torus D i))^p.2 * toralBinomial D i a p.1) ⊗ₜ[k]
          ((weight (D.param i) (-b) • specialize D (torusInv D i))^p.1 * toralBinomial D i b p.2)) := by
  let z : integral D ⊗[Coeff] integral D :=
    ∑ p ∈ antidiagonal n, liftTerm D i a b p.1 p.2
  have hz : tensorMap D z = coproduct (generic D) (integralBinomial D i (a+b) n).val := by
    simp only [z, map_sum, tensorMap_liftTerm]
    exact (delta_generic D i a b n).symm
  rw [toralBinomial, specializedCoproduct_apply, deltaOnIntegral_eq D _ z hz]
  simp only [z, map_sum, liftTerm, specializeTensor_tmul, map_mul, map_pow,
    specialize_smul, map_local_weight _ _ (eval_weight _)]
  rfl

end CatLib.QuantumGroup.Lusztig
