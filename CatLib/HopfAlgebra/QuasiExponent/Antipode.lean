/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:39:17 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Basic

/-! # Unipotent inner automorphisms and the order of the squared antipode -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

open Module

/-- A unipotent unit whose conjugation has finite order is central. -/
theorem central_of_power (K : Type*) [Field K] [CharZero K] {A : Type*} [Ring A]
    [Algebra K A] [FiniteDimensional K A] (a : Aˣ) (h : IsNilpotent (a.val - 1))
    {m : ℕ} (hm : 0 < m) (c : ∀ x, Commute (a.val ^ m) x) (x : A) : Commute a.val x := by
  let L := LinearMap.mulLeft K a.val
  let R := LinearMap.mulRight K a.inv
  have hl : Near L 1 := by
    have e : Near a.val 1 := ⟨.one_right _,h⟩
    have t := e.map (Algebra.lmul K A)
    rw [map_one] at t
    exact t
  have hr : Near R 1 := by
    have ci : Commute a.inv a.val := a.inv_val.trans a.val_inv.symm
    have n := (ci.sub_right (Commute.one_right _)).isNilpotent_mul_left h
    rw [mul_sub,a.inv_val,mul_one] at n
    have e : R - 1 = LinearMap.mulRight K (a.inv - 1) := by ext; simp [R,mul_sub]
    obtain ⟨i,hi⟩ := (show IsNilpotent (a.inv - 1) by simpa only [neg_sub] using n.neg)
    exact ⟨.one_right _,⟨i,by rw [e,LinearMap.pow_mulRight,hi]; ext; simp⟩⟩
  have t : Commute L R := LinearMap.ext fun y => (mul_assoc a.val y a.inv).symm
  have p : Near (L * R) 1 := by
    have r := hl.mul_right t (Commute.one_left R)
    rw [one_mul] at r
    exact r.trans hr (.one_right _)
  have q : (L * R) ^ m = 1 := by
    rw [t.mul_pow,LinearMap.pow_mulLeft,LinearMap.pow_mulRight]
    ext y
    change a.val ^ m * (y * a.inv ^ m) = y
    rw [← mul_assoc,(c y).eq,mul_assoc,← (show a.val ^ m * a.inv ^ m = 1 from
      (a ^ m).val_inv).symm,mul_one]
  have eq := Near.torsion_eq K hm p q (one_pow _)
  have e : a.val * (x * a.inv) = x := DFunLike.congr_fun eq x
  exact (by simpa [mul_assoc] using congrArg (fun y => y * a.val) e : a.val * x = x * a.val)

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

omit [CharZero k] in
theorem dimension_pos : 0 < finrank k H := by
  have : Nontrivial H := ⟨0,1,fun e => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k H) e)⟩
  exact finrank_pos

theorem central {n : ℕ} (d : qexp k H ∣ n) (x : B) : Commute ((U)^n) x := by
  refine central_of_power k ((q).drinfeldUnit ^ n) ((QuasiExponent.dvd_iff k H n).mp d)
    (Nat.mul_pos (by decide : 0 < 2) (dimension_pos k H)) (fun y => ?_) x
  rw [Units.val_pow_eq_pow_val, pow_right_comm, ← central_power]
  exact (((q).centralDrinfeldUnit_commutes y).pow_left _).pow_left _

local notation "S" => antipode k (A := H)

omit [CharZero k] in
theorem conjugate (n : ℕ) (x : H) :
    ofAlgebra k H ((((S)^2)^n) x) * (U)^n = (U)^n * ofAlgebra k H x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ ((S)^2),End.mul_apply,pow_succ (U),← mul_assoc,ih,mul_assoc]
    have e : ofAlgebra k H (((S)^2) x) * (U) = (U) * ofAlgebra k H x := by
      change ofAlgebra k H ((S) ((S) x)) * _ = _
      rw [← antipode_ofAlgebra,← antipode_ofAlgebra,(q).antipode_sq_conjugate,
        mul_assoc, (q).drinfeldUnit.inv_val,mul_one]
    rw [e,← mul_assoc]

theorem square_order : orderOf ((S)^2) ∣ qexp k H := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  ext x
  apply ofAlgebra_injective k H
  apply ((q).drinfeldUnit.isUnit.pow (qexp k H)).mul_left_inj.mp
  rw [conjugate,(central k H dvd_rfl _).eq]
  rfl

omit [CharZero k] in
theorem groupLike_difference (g : GroupLike k H) (n m j : ℕ) :
    difference k H n m j g.val = (g.val ^ n - 1)^m * g.val ^ j := by
  induction m generalizing j with
  | zero => rw [difference_zero,groupLike_power k H g.isGroupLikeElem_val,pow_zero,one_mul]
  | succ m ih =>
    rw [difference_succ, LinearMap.sub_apply,ih,ih,pow_succ,mul_assoc,sub_mul,one_mul,pow_add,mul_sub]

theorem groupLike_order (g : GroupLike k H) : orderOf g ∣ qexp k H := by
  obtain ⟨m,hm⟩ := (difference_test k H _).mp (dvd_rfl (a := qexp k H))
  have w := groupLike_difference k H g (qexp k H) m 0
  rw [hm,LinearMap.zero_apply,pow_zero,mul_one] at w
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply GroupLike.val_injective
  rw [GroupLike.val_pow,GroupLike.val_one]
  apply Near.torsion_eq k (dimension_pos k H) ⟨.one_right _,⟨m,w.symm⟩⟩ _ (one_pow _)
  rw [pow_right_comm,← GroupLike.val_pow,
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_groupLike_dvd_finrank k H g), GroupLike.val_one,one_pow]

end CatLib.QuasiExponent
