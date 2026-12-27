/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Datum
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.Algebra.Basic

/-!
# Monomials in a family of commuting torus elements

The same calculation applies to the Drinfeld–Jimbo generators and the
zero modes of the quantum loop algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

/-- Evaluate the symmetric pairing with a simple root on the full root lattice. -/
noncomputable def CartanDatum.rootPairing {I : Type*} (C : CartanDatum I) (j : I) :
    (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i => (zmultiplesHom ℤ) ((C.d i : ℤ) * C.A i j)

variable {I A : Type*} [Ring A] (u : I → Aˣ) (hu : ∀ i j, Commute (u i) (u j))

include hu in
/-- Integer powers of any two of the generators commute. -/
theorem torus_zpow_comm (i j : I) (a b : ℤ) :
    Commute (u i ^ a) (u j ^ b) := (hu i j).zpow_zpow a b

/-- The torus monomial of an integral linear combination of the simple roots. -/
def torusMonomial (μ : I →₀ ℤ) : Aˣ :=
  μ.support.noncommProd (fun i => u i ^ μ i)
    fun i _ j _ _ => torus_zpow_comm u hu i j _ _

/-- The monomial can be taken over any finite set that contains the support. -/
theorem torusMonomial_eq {μ : I →₀ ℤ} {S : Finset I} (hS : μ.support ⊆ S) :
    torusMonomial u hu μ =
      S.noncommProd (fun i => u i ^ μ i) fun i _ j _ _ => torus_zpow_comm u hu i j _ _ := by
  classical
  induction S using Finset.strongInduction generalizing μ with
  | _ S ih =>
    by_cases h : μ.support = S
    · subst h; rfl
    · obtain ⟨a, haS, ha⟩ := Finset.exists_of_ssubset (hS.ssubset_of_ne h)
      rw [← Finset.noncommProd_erase_mul S haS _ fun i _ j _ _ => torus_zpow_comm u hu i j _ _,
        ← ih (S.erase a) (Finset.erase_ssubset haS) (Finset.subset_erase.2 ⟨hS, ha⟩),
        Finsupp.notMem_support_iff.1 ha, zpow_zero, mul_one]

/-- The monomial of zero is `1`. -/
@[simp]
theorem torusMonomial_zero : torusMonomial u hu (0 : I →₀ ℤ) = 1 := by
  simp [torusMonomial]

/-- The monomial of a sum is the product of the monomials. -/
theorem torusMonomial_add (μ ν : I →₀ ℤ) :
    torusMonomial u hu (μ + ν) = torusMonomial u hu μ * torusMonomial u hu ν := by
  classical
  rw [torusMonomial_eq u hu (S := μ.support ∪ ν.support) Finsupp.support_add,
    torusMonomial_eq u hu (μ := μ) (S := μ.support ∪ ν.support) Finset.subset_union_left,
    torusMonomial_eq u hu (μ := ν) (S := μ.support ∪ ν.support) Finset.subset_union_right]
  have h := Finset.noncommProd_mul_distrib (s := μ.support ∪ ν.support)
    (fun i => u i ^ μ i) (fun i => u i ^ ν i)
    (fun i _ j _ _ => torus_zpow_comm u hu i j _ _) (fun i _ j _ _ => torus_zpow_comm u hu i j _ _)
    (fun i _ j _ _ => torus_zpow_comm u hu i j _ _)
  rw [← h]
  exact Finset.noncommProd_congr rfl (fun i _ => by simp [zpow_add]) _

/-- The monomial of a unit vector is `k_i`. -/
@[simp]
theorem torusMonomial_single (i : I) (n : ℤ) :
    torusMonomial u hu (Finsupp.single i n) = u i ^ n := by
  classical
  rw [torusMonomial_eq u hu (S := {i}) Finsupp.support_single_subset, Finset.noncommProd_singleton,
    Finsupp.single_eq_same]

variable {k : Type*} [Field k]

/-- A unit that scales `x` scales it by the powers. -/
theorem units_zpow_mul {B : Type*} [Ring B] [Algebra k B] {u : Bˣ} {b : B} {c : kˣ}
    (h : (u : B) * b = (c : k) • (b * u)) (n : ℤ) :
    ((u ^ n : Bˣ) : B) * b = ((c ^ n : kˣ) : k) • (b * ((u ^ n : Bˣ) : B)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, Units.val_mul, mul_comm (c : k)]
  | pred n ih =>
    have h' : ((u⁻¹ : Bˣ) : B) * b = ((c⁻¹ : kˣ) : k) • (b * ((u⁻¹ : Bˣ) : B)) := by
      have := congrArg (fun z => ((u⁻¹ : Bˣ) : B) * z * ((u⁻¹ : Bˣ) : B)) h
      simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, Units.inv_mul, one_mul,
        Units.mul_inv_cancel_right] at this
      rw [this, smul_smul, Units.inv_mul, one_smul]
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, mul_assoc, h', mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, Units.val_mul, mul_comm ((c⁻¹ : kˣ) : k)]

/-- The covariance relation extends from simple roots to any torus monomial. -/
theorem torusMonomial_mul [Algebra k A] (C : CartanDatum I) (q : kˣ)
    (j : I) (s : ℤ) (x : A)
    (hx : ∀ i, (u i : A) * x = (((q ^ C.d i) ^ (s * C.A i j) : kˣ) : k) • (x * u i))
    (μ : I →₀ ℤ) :
    (torusMonomial u hu μ : A) * x = ((q ^ (s * C.rootPairing j μ) : kˣ) : k) •
      (x * (torusMonomial u hu μ : A)) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    rw [torusMonomial_add, Units.val_mul, mul_assoc, hν, mul_smul_comm, ← mul_assoc, hμ,
      smul_mul_assoc, smul_smul, mul_assoc, ← Units.val_mul, ← zpow_add, map_add, mul_add,
      add_comm]
  | single i n =>
    rw [torusMonomial_single, units_zpow_mul (hx i) n]
    congr 2
    simp only [CartanDatum.rootPairing, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, smul_eq_mul, ← zpow_natCast q (C.d i), ← zpow_mul]
    congr 1
    ring

end CatLib.QuantumGroup
