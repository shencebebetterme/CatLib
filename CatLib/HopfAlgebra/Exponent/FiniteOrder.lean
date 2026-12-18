/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:31:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Unipotence
public import CatLib.HopfAlgebra.Exponent.Naturality
public import Mathlib.LinearAlgebra.Semisimple

/-! # Descent of unipotent powers and finite exponent in positive characteristic -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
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

open Module
local notation "Z" => Units.val (QuasitriangularStructure.centralDrinfeldUnit (q))
local notation "N" => finrank k H
set_option maxHeartbeats 800000

/-- Read elements of the double as linear operators on H. This is a
linear equivalence, with no assertion about multiplication. -/
def decode : B ≃ₗ[k] End k H :=
  (code k H).symm.trans ((convEquiv k H).toLinearEquiv.trans
    (WithConv.linearEquiv k (H →ₗ[k] H)))

theorem decode_power (n : ℕ) : decode k H ((U)^n) = (power k H n).ofConv := by
  rw [← code_power,decode,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,tensorPower,AlgEquiv.toLinearEquiv_apply,AlgEquiv.apply_symm_apply]
  rfl

/-- Higher differences of the twisted power sequence, starting at j with step n. -/
def difference (n m j : ℕ) : End k H := decode k H (((U)^n - 1)^m * (U)^j)

theorem difference_zero (n j : ℕ) : difference k H n 0 j = (power k H j).ofConv := by
  rw [difference,pow_zero,one_mul,decode_power]

theorem difference_succ (n m j : ℕ) : difference k H n (m+1) j =
    difference k H n m (n+j) - difference k H n m j := by
  unfold difference
  rw [pow_succ,mul_assoc,sub_mul,one_mul,mul_sub,← pow_add,map_sub]

theorem difference_iff (n m : ℕ) : difference k H n m 0 = 0 ↔ ((U)^n - 1)^m = 0 := by
  rw [difference,pow_zero,mul_one,map_eq_zero_iff _ (decode k H).injective]

variable (K : Type u) [Field K] [Algebra k K]
local notation "E" => K ⊗[k] H

theorem difference_extend (n m j : ℕ) (x : H) :
    difference K (E) n m j (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] difference k H n m j x := by
  induction m generalizing j with
  | zero => rw [difference_zero,difference_zero,power_extend]
  | succ m ih =>
    rw [difference_succ,difference_succ,LinearMap.sub_apply,LinearMap.sub_apply,ih,ih,
      TensorProduct.tmul_sub]

theorem unipotent : ((U) ^ bound k H - 1) ^ ((N)^2) = 0 := by
  let F := AlgebraicClosure k
  have e := (difference_iff F (F ⊗[k] H) _ _).mpr (unipotent_split F (F ⊗[k] H))
  unfold bound at e ⊢
  rw [Module.finrank_baseChange] at e
  rw [← difference_iff]
  ext x
  apply Module.Flat.tensorProduct_mk_injective k H F
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, ← difference_extend, e]
  simp

open Polynomial in
/-- Corollary 4.9, in contrapositive form. -/
theorem finite_of_semisimple (h : (Algebra.lmul k (B) (U)).IsSemisimple) :
    exponent k H ≠ 0 := by
  let L := Algebra.lmul k (B)
  have s : (L ((U) ^ bound k H - 1)).IsSemisimple := by
    rw [map_sub,map_pow,map_one]
    have h' := h.aeval (X ^ bound k H - 1)
    rw [map_sub,map_pow,map_one,aeval_X] at h'
    exact h'
  have z := End.eq_zero_of_isNilpotent_isSemisimple
    (IsNilpotent.map (show IsNilpotent ((U)^bound k H - 1) from ⟨_,unipotent k H⟩) L) s
  have e : (U)^bound k H = 1 := sub_eq_zero.mp (by simpa [L] using DFunLike.congr_fun z 1)
  exact ne_zero_of_dvd_ne_zero (bound_pos k H).ne' (orderOf_dvd_iff_pow_eq_one.mpr e)

theorem positive_bound (p : ℕ) [hp : Fact p.Prime] [CharP k p] (m : ℕ) (h : (N)^2 ≤ p^m) :
    exponent k H ∣ bound k H * p^m := by
  have : Nontrivial (B) := ⟨0,1,fun e => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k (B)) e)⟩
  have : CharP (B) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  rw [exponent,orderOf_dvd_iff_pow_eq_one,pow_mul,← sub_eq_zero,← one_pow (p^m) (M := B),
    ← sub_pow_char_pow_of_commute p m (Commute.one_right _)]
  exact pow_eq_zero_of_le h (unipotent k H)

/-- Corollary 4.10. No assumption on semisimplicity or cosemisimplicity. -/
theorem finite_positive (p : ℕ) [hp : Fact p.Prime] [CharP k p] : exponent k H ≠ 0 :=
  ne_zero_of_dvd_ne_zero (mul_ne_zero (bound_pos k H).ne' (pow_ne_zero _ hp.out.ne_zero))
    (positive_bound k H p ((N)^2) (Nat.lt_pow_self hp.out.one_lt).le)

end CatLib.HopfExponent
