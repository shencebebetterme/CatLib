/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/BraidRep/GenericVerma/Action.
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Bialgebra
public import CatLib.HopfAlgebra.Coalgebra
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Module

/-! # The Verma representation of quantum sl₂

Use the ordinary F-powers of a highest vector as the basis. This realizes the module
directly from the defining relations, without dividing by quantum factorials. -/

@[expose] public section
noncomputable section

namespace CatLib.QuantumSL2.Verma
open QuantumSL2Generator Finsupp

variable {k : Type*} [Field k] (q s : kˣ)

local notation "Q" => (q : k)
local notation "S" => (s : k)
local notation "d" => (Q - Q⁻¹)

/-- The basis vector Fʲ v. -/
def v (k : Type*) [Field k] (j : ℕ) : ℕ →₀ k := single j 1

/-- The raising coefficient on Fʲ v. -/
def raiseCoeff (j : ℕ) : k :=
  quantumInteger k q j * (S * Q⁻¹ ^ (j-1) - S⁻¹ * Q ^ (j-1)) / d

@[simp] theorem raiseCoeff_zero : raiseCoeff q s 0 = 0 := by
  simp [raiseCoeff, quantumInteger]

/-- The difference of successive raising coefficients is the Cartan commutator. -/
theorem raiseCoeff_succ_sub (j : ℕ) :
    raiseCoeff q s (j+1) - raiseCoeff q s j =
      d⁻¹ * (S * Q⁻¹ ^ (2*j) - S⁻¹ * Q ^ (2*j)) := by
  by_cases hd : d = 0
  · simp [raiseCoeff, hd]
  cases j with
  | zero =>
    simp [raiseCoeff, quantumInteger, div_eq_mul_inv, hd]
    ring
  | succ j =>
    simp only [raiseCoeff, quantumInteger, zpow_neg, zpow_natCast,
      Nat.add_sub_cancel, pow_mul', pow_succ, mul_inv_rev, ← inv_pow, div_eq_mul_inv]
    have h1 := mul_inv_cancel₀ hd
    have h2 := mul_inv_cancel₀ q.ne_zero
    have h3 : Q ^ j * Q⁻¹ ^ j = 1 := by rw [← mul_pow, h2, one_pow]
    grobner

/-- The four operators on the Verma basis. -/
def generator : QuantumSL2Generator → Module.End k (ℕ →₀ k)
  | E => Finsupp.linearCombination k fun j => raiseCoeff q s j • v k (j-1)
  | F => Finsupp.linearCombination k fun j => v k (j+1)
  | K => Finsupp.linearCombination k fun j => (S * Q⁻¹ ^ (2*j)) • v k j
  | Kinv => Finsupp.linearCombination k fun j => (S⁻¹ * Q ^ (2*j)) • v k j

@[simp] theorem generator_E (j : ℕ) :
    generator q s E (v k j) = raiseCoeff q s j • v k (j-1) := by
  simp [generator, v]

@[simp] theorem generator_F (j : ℕ) :
    generator q s F (v k j) = v k (j+1) := by
  simp [generator, v]

@[simp] theorem generator_K (j : ℕ) :
    generator q s K (v k j) = (S * Q⁻¹ ^ (2*j)) • v k j := by
  simp [generator, v]

@[simp] theorem generator_Kinv (j : ℕ) :
    generator q s Kinv (v k j) = (S⁻¹ * Q ^ (2*j)) • v k j := by
  simp [generator, v]

theorem hom_ext {M : Type*} [AddCommMonoid M] [Module k M] {f g : (ℕ →₀ k) →ₗ[k] M}
    (h : ∀ j, f (v k j) = g (v k j)) : f = g := by
  refine Finsupp.lhom_ext fun a b => ?_
  rw [show single a b = b • v k a by simp [v], map_smul, map_smul, h]

theorem relations : Relations q (generator q s) where
  inv_right := by
    apply hom_ext
    intro j
    simp only [Module.End.mul_apply, generator_Kinv, map_smul, generator_K, smul_smul,
      Module.End.one_apply]
    rw [show S⁻¹ * Q ^ (2*j) * (S * Q⁻¹ ^ (2*j)) = 1 by rw [inv_pow]; field_simp, one_smul]
  inv_left := by
    apply hom_ext
    intro j
    simp only [Module.End.mul_apply, generator_Kinv, map_smul, generator_K, smul_smul,
      Module.End.one_apply]
    rw [show S * Q⁻¹ ^ (2*j) * (S⁻¹ * Q ^ (2*j)) = 1 by rw [inv_pow]; field_simp, one_smul]
  conjugate_E := by
    apply hom_ext
    rintro (_|j)
    · simp
    simp only [Module.End.mul_apply, generator_Kinv, map_smul, generator_E, generator_K,
      LinearMap.smul_apply, Nat.add_sub_cancel, smul_smul]
    congr 1
    rw [mul_add, pow_add, mul_one, inv_pow]
    field_simp
  conjugate_F := by
    apply hom_ext
    intro j
    simp only [Module.End.mul_apply, generator_Kinv, map_smul, generator_F, generator_K,
      LinearMap.smul_apply, smul_smul]
    congr 1
    rw [mul_add, pow_add, mul_one, inv_pow]
    field_simp
  commutator := by
    apply hom_ext
    intro j
    have hf : generator q s F (generator q s E (v k j)) = raiseCoeff q s j • v k j := by
      cases j <;> simp
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hf]
    simp only [generator_F, generator_E,
      Nat.add_sub_cancel, LinearMap.smul_apply, LinearMap.sub_apply, generator_K, generator_Kinv,
      ← sub_smul, smul_smul, raiseCoeff_succ_sub]

/-- The Verma representation of highest weight s. -/
def rep : QuantumSL2 q →ₐ[k] Module.End k (ℕ →₀ k) := lift q _ (relations q s)

@[simp] theorem rep_gen (i : QuantumSL2Generator) :
    rep q s (gen q i) = generator q s i :=
  lift_gen q _ _ i

/-- The chosen basis consists of ordinary powers of the lowering generator. -/
theorem rep_pow_F (j : ℕ) : rep q s ((gen q F)^j) (v k 0) = v k j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, rep_gen, generator_F]

/-- The Verma module is cyclic, even when some quantum integers vanish. -/
theorem cyclic (x : ℕ →₀ k) : ∃ u : QuantumSL2 q, rep q s u (v k 0) = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨u + w, by simp⟩
  | single j a => exact ⟨a • (gen q F)^j, by rw [map_smul, LinearMap.smul_apply, rep_pow_F]; simp [v]⟩

end CatLib.QuantumSL2.Verma
end
