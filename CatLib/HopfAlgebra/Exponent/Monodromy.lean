/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:00:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Grouplike
public import CatLib.HopfAlgebra.Quantum.DrinfeldCoproduct

/-! # The monodromy order and all solutions of the Drinfeld coproduct equation -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

open QuasitriangularStructure TensorLeg

theorem groupLike_of_delta {k A : Type*} [Field k] [Ring A] [Bialgebra k A]
    {x : A} (hx : x ≠ 0) (h : comul (R := k) x = x ⊗ₜ[k] x) : IsGroupLikeElem k x := by
  refine ⟨?_, h⟩
  have e := congrArg (TensorProduct.lid k A) (rTensor_counit_comul (R := k) x)
  rw [h] at e
  apply smul_left_injective k hx
  simpa using e

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

local notation "Δ" => Bialgebra.comulAlgHom k (B)

/-- The tensor implementing double braiding. -/
def monodromy : B ⊗[k] B := (flipUnit (q).R * (q).R).val

theorem drinfeld_delta : (Δ) (U) * monodromy k H = (U) ⊗ₜ[k] (U) := by
  rw [(q).delta_drinfeld_of_finiteDimensional.1, monodromy, mul_assoc, Units.inv_mul, mul_one]

theorem monodromy_power {x : B}
    (h : (Δ) x * monodromy k H = x ⊗ₜ[k] x) (n : ℕ) :
    (Δ) (x^n) * monodromy k H ^ n = (x^n) ⊗ₜ[k] (x^n) := by
  have c : Commute ((Δ) x) (monodromy k H) := ((q).monodromy_commutes_delta x).symm
  rw [map_pow, ← c.mul_pow, h, Algebra.TensorProduct.tmul_pow]

theorem monodromy_of_power {x : B} (h : (Δ) x * monodromy k H = x ⊗ₜ[k] x)
    {n : ℕ} (e : x^n = 1) : monodromy k H ^ n = 1 := by
  have w := monodromy_power k H h n
  rwa [e, map_one, one_mul, ← Algebra.TensorProduct.one_def] at w

/-- Theorem 2.5(3). -/
theorem monodromy_iff (n : ℕ) : monodromy k H ^ n = 1 ↔ exponent k H ∣ n := by
  rw [exponent, orderOf_dvd_iff_pow_eq_one]
  refine ⟨fun e => ?_, monodromy_of_power k H (drinfeld_delta k H)⟩
  have w := monodromy_power k H (drinfeld_delta k H) n
  rw [e, mul_one] at w
  have : Nontrivial (B) := ⟨0,1, fun e => zero_ne_one (α := k) (by
    simpa using congrArg (Bialgebra.counitAlgHom k (B)) e)⟩
  exact grouplike_drinfeld k H (groupLike_of_delta ((q).drinfeldUnit.isUnit.pow n).ne_zero w)

theorem solution_factors {v : B} (hv : v ≠ 0)
    (h : (Δ) v * monodromy k H = v ⊗ₜ[k] v) :
    ∃ x : B, IsGroupLikeElem k x ∧ v = x * (U) := by
  let x := v * (q).drinfeldUnit.inv
  have e : v = x * (U) := by simp [x, mul_assoc]
  refine ⟨x, groupLike_of_delta (fun hz => hv (by rw [e, hz, zero_mul])) ?_, e⟩
  rw [e, map_mul, mul_assoc] at h
  rw [(drinfeld_delta k H), ← Algebra.TensorProduct.tmul_mul_tmul] at h
  let u := tensorSquareUnit (k := k) (q).drinfeldUnit
  change (Δ) x * u.val = (x ⊗ₜ[k] x) * u.val at h
  have w := congrArg (fun z => z * u.inv) h
  simp only [mul_assoc, u.val_inv, mul_one] at w
  exact w

/-- Theorem 2.5(4). -/
theorem solution_iff {v : B} (hv : v ≠ 0)
    (h : (Δ) v * monodromy k H = v ⊗ₜ[k] v) (n : ℕ) :
    v ^ n = 1 ↔ exponent k H ∣ n := by
  refine ⟨fun e => (monodromy_iff k H n).mp (monodromy_of_power k H h e), fun hn => ?_⟩
  obtain ⟨x,hx,rfl⟩ := solution_factors k H hv h
  have c : Commute x (U) := by
    have e := (q).antipode_sq_conjugate x
    rw [hx.antipode_antipode] at e
    exact (congrArg (fun z => z * (U)) e).trans (by simp [mul_assoc])
  have d : (U) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp hn
  obtain ⟨m,rfl⟩ := hn
  rw [c.mul_pow, d, pow_mul, double_groupLike_power k H hx, one_pow, mul_one]

end CatLib.HopfExponent
