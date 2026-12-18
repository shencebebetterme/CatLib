/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:35:34 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Torsion
public import CatLib.HopfAlgebra.Exponent.FiniteOrder
public import CatLib.HopfAlgebra.Exponent.Dimension

/-! # The quasi-exponent as the order of the torsion part -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

set_option maxHeartbeats 800000
variable [CharZero k]

theorem exists_part :
    ∃ y ∈ Algebra.adjoin k ({(U)} : Set (B)), Near (U) y ∧ y ^ bound k H = 1 :=
  Near.torsion_part k (bound_pos k H) ⟨_,unipotent k H⟩

def part : B := (exists_part k H).choose

theorem part_mem : part k H ∈ Algebra.adjoin k ({(U)} : Set (B)) :=
  (exists_part k H).choose_spec.1

theorem near_part : Near (U) (part k H) := (exists_part k H).choose_spec.2.1

theorem part_pow : part k H ^ bound k H = 1 := (exists_part k H).choose_spec.2.2

/-- The order of the semisimple part of u. See `dvd_iff` for the
equivalence with the least unipotent power. -/
def qexp : ℕ := orderOf (part k H)

theorem dvd_bound : qexp k H ∣ bound k H :=
  orderOf_dvd_iff_pow_eq_one.mpr (part_pow k H)

theorem positive : 0 < qexp k H :=
  Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (bound_pos k H).ne' (dvd_bound k H))

theorem dvd_iff (n : ℕ) : qexp k H ∣ n ↔ IsNilpotent ((U)^n - 1) := by
  have h := (near_part k H).pow n
  rw [qexp,orderOf_dvd_iff_pow_eq_one]
  refine ⟨fun e => e ▸ h.nil,fun g => ?_⟩
  exact Near.unique k (bound_pos k H) h ⟨.one_right _,g⟩
    (by rw [pow_right_comm,part_pow,one_pow]) (one_pow _)

theorem least : IsLeast {n : ℕ | 0 < n ∧ IsNilpotent ((U)^n - 1)} (qexp k H) :=
  ⟨⟨positive k H,(dvd_iff k H _).mp dvd_rfl⟩,
   fun n h => Nat.le_of_dvd h.1 ((dvd_iff k H n).mpr h.2)⟩

theorem difference_test (n : ℕ) : qexp k H ∣ n ↔ ∃ m, difference k H n m 0 = 0 := by
  simp only [dvd_iff,difference_iff,IsNilpotent]

theorem dvd_exponent : qexp k H ∣ exponent k H := by
  rw [dvd_iff,exponent,pow_orderOf_eq_one,sub_self]
  exact ⟨1,pow_one _⟩

theorem eq_exponent (h : exponent k H ≠ 0) : qexp k H = exponent k H := by
  have t : (U) ^ exponent k H = 1 := pow_orderOf_eq_one _
  have g : part k H = (U) := Near.torsion_eq k
    (Nat.mul_pos (bound_pos k H) (Nat.pos_of_ne_zero h)) (near_part k H).symm
    (by rw [pow_mul,part_pow,one_pow]) (by rw [mul_comm,pow_mul,t,one_pow])
  rw [qexp,g,exponent]

theorem semisimple [IsSemisimpleRing H] : qexp k H = exponent k H := by
  apply eq_exponent
  have : Nontrivial H := ⟨0,1,fun e => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k H) e)⟩
  let K := AlgebraicClosure k
  have : IsSemisimpleRing (K ⊗[k] H) := IntegralPairing.isSemisimpleRing_baseChange k K H
  have h := (period_iff K (K ⊗[k] H) (IntegralPairing.antipode_sq_eq_one K _) _).mp
    (cubic_charZero K _)
  rw [HopfExponent.baseChange, Module.finrank_baseChange] at h
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero 3 Module.finrank_pos.ne') h

end CatLib.QuasiExponent
