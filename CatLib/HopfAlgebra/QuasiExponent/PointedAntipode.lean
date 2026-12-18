/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:41:32 +08:00
-/
module

public import CatLib.HopfAlgebra.CoradicalFixed
public import CatLib.HopfAlgebra.TaftWilson
public import CatLib.HopfAlgebra.Primitive.Operations
public import CatLib.HopfAlgebra.QuasiExponent.Antipode
public import CatLib.HopfAlgebra.Exponent.Canonical
public import Mathlib.GroupTheory.Exponent

/-! # The order of the squared antipode of a pointed Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble HopfExponent
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

local notation "S" => antipode k (A := H)
local notation "G" => GroupLike k H
local notation "E" => Monoid.exponent (G)
set_option maxHeartbeats 800000

theorem group_exponent_dvd : (E) ∣ Module.finrank k H :=
  Monoid.exponent_dvd.mpr (orderOf_groupLike_dvd_finrank k H)

theorem square_pair (n : ℕ) (a : D) (x : H) :
    ((square k (D) ^ n) a).ofConv x = a.ofConv ((((S)^2)^n) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (square k (D)),pow_succ ((S)^2), Module.End.mul_apply]
    exact ih (((S)^2) x)

omit [FiniteDimensional k H] in
theorem square_grouplike (g : G) (n : ℕ) : (((S)^2)^n) g.val = g.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ ((S)^2), Module.End.mul_apply,
      show ((S)^2) g.val = g.val from g.isGroupLikeElem_val.antipode_antipode,ih]

omit [FiniteDimensional k H] in
theorem square_skew (g h : G) {x : H} (hx : IsSkewPrimitiveElem k g.val h.val x) :
    ((S)^2) x = (h * g⁻¹).val * x * (h⁻¹ * g).val := by
  change (S) ((S) x) = _
  rw [hx.antipode_eq h.isGroupLikeElem_val,map_neg,antipode_mul_antidistrib,
    antipode_mul_antidistrib,g.isGroupLikeElem_val.antipode_antipode,
    h.isGroupLikeElem_val.antipode_antipode,hx.antipode_eq h.isGroupLikeElem_val]
  simp [mul_assoc]

omit [FiniteDimensional k H] in
theorem skew_fixed (g h : G) {x : H} (hx : IsSkewPrimitiveElem k g.val h.val x) :
    (((S)^2)^(E)) x = x := by
  have e (n : ℕ) : (((S)^2)^n) x = ((h * g⁻¹)^n).val * x * ((h⁻¹ * g)^n).val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' ((S)^2),Module.End.mul_apply,ih]
      have mul (a b : H) : ((S)^2) (a*b) = ((S)^2) a * ((S)^2) b := (square k H).map_mul _ _
      rw [mul,mul,show ((S)^2) _ = _ from ((h*g⁻¹)^n).isGroupLikeElem_val.antipode_antipode,
        show ((S)^2) _ = _ from ((h⁻¹*g)^n).isGroupLikeElem_val.antipode_antipode,
        square_skew k H g h hx,pow_succ (h*g⁻¹),pow_succ' (h⁻¹*g)]
      simp only [GroupLike.val_mul,mul_assoc]
  rw [e,Monoid.pow_exponent_eq_one,Monoid.pow_exponent_eq_one,GroupLike.val_one,one_mul,mul_one]

variable [CharZero k] (pt : IsPointedCoalgebra k H)
include pt

/-- Etingof–Gelaki 4.4. Averaging on the dual avoids passing to the associated graded. -/
theorem pointed_square : orderOf ((S)^2) ∣ (E) := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have nz : (↑(4 * Module.finrank k H : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by decide) (dimension_pos k H)).ne'
  apply finite_order_eq_one_of_first k H _ _ (square_pair k H (E)) nz
  · rw [← pow_mul,← pow_mul, mul_comm 2]
    exact orderOf_dvd_iff_pow_eq_one.mp ((antipode_order_dvd k H).trans
      ((dvd_mul_left ..).trans (dvd_mul_right ..)))
  · rw [TaftWilson.coradical_one_eq_span pt]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => (((S)^2)^(E)) x = x) ?_
      (map_zero _) (fun _ _ _ _ a b => by rw [map_add,a,b])
      (fun _ _ _ a => by rw [map_smul,a]) hx
    rintro _ (⟨g,rfl⟩ | ⟨g,h,e⟩)
    · exact square_grouplike k H g _
    · exact skew_fixed k H g h e

theorem pointed_square_dimension : orderOf ((S)^2) ∣ Module.finrank k H :=
  (pointed_square k H pt).trans (group_exponent_dvd k H)

end CatLib.QuasiExponent
