/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:42:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerWeights

/-! # Raising operators on divided-power strings

The rank-one commutator with `Fᵢ⁽ⁿ⁺¹⁾` is proved over the rational function
field. We clear only the denominator of the Cartan factor in the integral
form. Thus the resulting identity holds even at a zero of `[n+1]!`.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial (T)
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)

/-- The factor `(qᵢᶜ Kᵢ - qᵢ⁻ᶜ Kᵢ⁻¹)/(qᵢ - qᵢ⁻¹)` in the toral binomial. -/
def cartanFactor (i : ι) (c : ℤ) : U D :=
  D.coeff i • (weight (D.param i) c • K D i - weight (D.param i) (-c) • Kinv D i)

theorem cartanFactor_zero (i : ι) :
    cartanFactor D i 0 = E D i * F D i - F D i * E D i := by
  simp [cartanFactor, commutator]

theorem cartanFactor_mul_F (i : ι) (c : ℤ) :
    cartanFactor D i c * F D i = F D i * cartanFactor D i (c-2) := by
  have h := K_mul_F D i i
  rw [Datum.w_inv, weight_inv] at h
  simp only [cartanFactor, smul_mul_assoc, sub_mul, h, Kinv_mul_F,
    Datum.w, D.diag, mul_smul_comm, mul_sub, smul_smul, ← weight_add,
    sub_eq_add_neg c, neg_add, neg_neg]

theorem E_mul_cartanFactor (i : ι) (c : ℤ) :
    E D i * cartanFactor D i c = cartanFactor D i (c-2) * E D i := by
  have h := weight_swap (D.param i) (a := D.A i i) (K_mul_E D i i)
  simp only [cartanFactor, smul_mul_assoc, sub_mul, mul_smul_comm, mul_sub, h,
    E_mul_Kinv, weight_inv, Datum.w, D.diag, smul_smul, ← weight_add, sub_eq_add_neg c,
    neg_add, neg_neg]

/-- Addition law combining the two adjacent terms of the straightening sum. -/
theorem cartanFactor_add (i : ι) (m j c : ℤ) :
    quantumInteger k (D.param i) (m+j) • cartanFactor D i c =
      quantumInteger k (D.param i) m • cartanFactor D i (c-j) +
      quantumInteger k (D.param i) j • cartanFactor D i (c+m) := by
  let q := D.param i
  have h₁ : quantumInteger k q (m+j) * weight q c =
      quantumInteger k q m * weight q (c-j) + quantumInteger k q j * weight q (c+m) := by
    rw [quantumInteger_add, sub_eq_add_neg, weight_add, weight_add]
    ring
  have h₂ : quantumInteger k q (m+j) * weight q (-c) =
      quantumInteger k q m * weight q (-(c-j)) + quantumInteger k q j * weight q (-(c+m)) := by
    rw [add_comm m j, quantumInteger_add, show -(c-j) = -c+j by ring, neg_add,
      weight_add, weight_add]
    ring
  unfold cartanFactor
  rw [smul_comm _ (D.coeff i), smul_comm (quantumInteger _ _ m) (D.coeff i),
    smul_comm (quantumInteger _ _ j) (D.coeff i), ← smul_add]
  apply congrArg (D.coeff i • ·)
  simp only [smul_sub, smul_smul, sub_add_sub_comm, ← add_smul]
  rw [h₁, h₂]

theorem E_mul_F_pow_succ (i : ι) (n : ℕ) :
    E D i * F D i ^ (n+1) = F D i ^ (n+1) * E D i +
      quantumInteger k (D.param i) (n+1 : ℕ) • (F D i ^ n * cartanFactor D i (-n)) := by
  have e : E D i * F D i = F D i * E D i + cartanFactor D i 0 := by
    rw [cartanFactor_zero, add_sub_cancel]
  induction n with
  | zero => simpa [quantumInteger_one] using e
  | succ n ih =>
    have h := cartanFactor_add D i (n+1 : ℕ) 1 (-(n+1 : ℕ) : ℤ)
    rw [neg_add_cancel, quantumInteger_one, one_smul, ← Nat.cast_succ, add_comm
      (_ • cartanFactor D i _) (cartanFactor D i 0),
      show (-(n+1 : ℕ) : ℤ)-1 = -(n : ℤ)-2 by omega] at h
    rw [pow_succ _ (n+1), ← mul_assoc, ih, add_mul, mul_assoc, e, mul_add,
      ← mul_assoc, smul_mul_assoc, mul_assoc (_ ^ n), cartanFactor_mul_F,
      ← mul_assoc (_ ^ n), ← pow_succ _ n, ← mul_smul_comm _ (_ ^ _) (cartanFactor _ _ (-(n+1 : ℕ))),
      h, mul_add, mul_smul_comm, add_assoc]

theorem E_mul_divided_neg (i : ι) (n : ℕ) :
    E (generic D) i * divided D .neg i (n+1) =
      divided D .neg i (n+1) * E (generic D) i +
      divided D .neg i n * cartanFactor (generic D) i (-n) := by
  let q := (generic D).param i
  have h : quantumInteger Frac q (n+1 : ℕ) ≠ 0 :=
    integer_ne_zero (D.pos i) (Nat.succ_pos _)
  simp only [divided, root, mul_smul_comm, smul_mul_assoc, E_mul_F_pow_succ, smul_add,
    smul_smul]
  rw [quantumFactorial_succ, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- Distinct simple roots of opposite sign commute at every divided order. -/
theorem dp_cross {i j : ι} (h : i ≠ j) (a b : ℕ) :
    dp D .pos i a * dp D .neg j b = dp D .neg j b * dp D .pos i a := by
  rw [dp, dp, ← map_mul, ← map_mul]
  apply congrArg (specialize D)
  apply Subtype.ext
  change divided D .pos i a * divided D .neg j b = divided D .neg j b * divided D .pos i a
  have e : Commute (E (generic D) i) (F (generic D) j) := E_mul_F (generic D) h
  simp only [divided, root, smul_mul_assoc, mul_smul_comm, (e.pow_pow a b).eq]
  rw [smul_comm]

/-- The specialized first-order toral binomial. -/
def factor (i : ι) (c : ℤ) : Specialized D :=
  D.coeff i • (weight (D.param i) c • specialize D (torus D i) -
    weight (D.param i) (-c) • specialize D (torusInv D i))

private theorem denominator (φ : Coeff →+* k) (q : kˣ)
    (h : ∀ a, φ (T a) = weight q a) (d : ℕ) :
    φ (T d - T (-(d : ℤ))) = ((q ^ d : kˣ) : k) - ((q ^ d : kˣ) : k)⁻¹ := by
  rw [map_sub, h, h, weight_eq, weight_eq, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Straightening `Eᵢ Fᵢ⁽ⁿ⁺¹⁾` without inverting a specialized quantum factorial. -/
theorem dp_pos_one_mul_neg (i : ι) (n : ℕ) :
    dp D .pos i 1 * dp D .neg i (n+1) =
      dp D .neg i (n+1) * dp D .pos i 1 + dp D .neg i n * factor D i (-n) := by
  have e : (T (D.d i) - T (-(D.d i : ℤ)) : Coeff) •
        (power D .pos i 1 * power D .neg i (n+1) - power D .neg i (n+1) * power D .pos i 1) =
      power D .neg i n * ((T (D.d i * -(n : ℤ)) : Coeff) • torus D i -
        (T (D.d i * -(-(n : ℤ))) : Coeff) • torusInv D i) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul,
      ← IsScalarTower.algebraMap_smul Frac (R := Coeff), denominator _ _ generic_weight,
      map_local_weight _ _ generic_weight]
    change _ • (divided D .pos i 1 * divided D .neg i (n+1) -
      divided D .neg i (n+1) * divided D .pos i 1) = divided D .neg i n * _
    rw [divided_one, root, E_mul_divided_neg, add_sub_cancel_left, cartanFactor,
      mul_smul_comm, smul_smul, Datum.coeff, show (generic D).param i = v ^ D.d i by rfl,
      mul_inv_cancel₀ (sub_ne_zero.mpr (v_pow_ne_inv (D.pos i))), one_smul]
    rfl
  have he := congrArg (specialize D) e
  simp only [specialize_smul, denominator _ _ (eval_weight _), map_mul, map_sub (specialize D),
    map_local_weight _ _ (eval_weight _)] at he
  rw [factor, mul_smul_comm, ← sub_eq_iff_eq_add', Datum.coeff]
  exact (inv_smul_eq_iff₀ (sub_ne_zero.mpr (D.admissible i))).mpr he.symm |>.symm

variable {X : FiniteModuleRep k (Specialized D)} {μ : ι → ℤ} {x : X.V}

theorem HasWeight.inv (hx : HasWeight D X μ x) (i : ι) :
    X.ρ (specialize D (torusInv D i)) x = weight (D.param i) (-(μ i)) • x := by
  have he : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
    (generator_relations D).inv_left i
  calc
    _ = X.ρ (specialize D (torusInv D i))
          (weight (D.param i) (-(μ i)) • X.ρ (specialize D (torus D i)) x) := by
      rw [hx i, smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]
    _ = _ := by rw [map_smul, ← Module.End.mul_apply, ← map_mul, he, map_one]; rfl

theorem HasWeight.factor (hx : HasWeight D X μ x) (i : ι) (c : ℤ) :
    X.ρ (factor D i c) x = quantumInteger k (D.param i) (μ i+c) • x := by
  simp only [Lusztig.factor, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    hx i, hx.inv D i, smul_smul, ← weight_add, ← sub_smul, quantumInteger, ← weight_eq]
  rw [add_comm c, add_comm (-c), ← neg_add, Datum.coeff, div_eq_mul_inv, mul_comm]

/-- On a highest vector the coefficient is a single quantum integer, for *all* orders. -/
theorem Highest.raise (hx : Highest D X μ x) (i : ι) (n : ℕ) :
    X.ρ (dp D .pos i 1) (X.ρ (dp D .neg i (n+1)) x) =
      quantumInteger k (D.param i) (μ i - n) • X.ρ (dp D .neg i n) x := by
  rw [← Module.End.mul_apply, ← map_mul, dp_pos_one_mul_neg, map_add, LinearMap.add_apply,
    map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx.killed i 1 (by decide),
    map_zero, zero_add, hx.weight.factor D, map_smul, sub_eq_add_neg]

/-- Raising by an arbitrary ordinary power gives a falling product of quantum integers. -/
theorem Highest.raise_pow (hx : Highest D X μ x) (i : ι) (a n : ℕ) :
    X.ρ (dp D .pos i 1 ^ a) (X.ρ (dp D .neg i (n+a)) x) =
      (∏ t ∈ Finset.range a, quantumInteger k (D.param i) (μ i - n - t)) •
        X.ρ (dp D .neg i n) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← add_assoc, pow_succ, map_mul, Module.End.mul_apply, hx.raise D,
      map_smul, ih, smul_smul, Finset.prod_range_succ, Nat.cast_add, ← sub_sub, mul_comm]

/-- Scalar formula for divided raising operators in orders with nonzero factorial.
The lowering operator may have arbitrarily high order. -/
theorem Highest.raise_divided (hx : Highest D X μ x) (i : ι) (a n : ℕ)
    (ha : quantumFactorial (D.param i) a ≠ 0) :
    X.ρ (dp D .pos i a) (X.ρ (dp D .neg i (n+a)) x) =
      ((∏ t ∈ Finset.range a, quantumInteger k (D.param i) (μ i - n - t)) /
        quantumFactorial (D.param i) a) • X.ρ (dp D .neg i n) x := by
  have h := hx.raise_pow D i a n
  rw [ordinary_pow, map_smul, LinearMap.smul_apply] at h
  rw [div_eq_inv_mul, ← smul_smul]
  exact ((inv_smul_eq_iff₀ ha).mpr h.symm).symm

end CatLib.QuantumGroup.Lusztig
