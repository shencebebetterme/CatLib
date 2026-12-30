/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:38:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineDegree

/-! # Roots in the normalization and their Kummer actions

A geometric element fixing a nonzero function acts by a constant
root of unity on its m-th roots. At a point where the function is
nonvanishing, inertia fixes the roots as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension
open Polynomial

variable {R k : Type} [CommRing R] [Field k] [Finite k] {P : NormalExtension R}
  {m : ℕ} {a x : P.S} (H : Constants P k)

omit [Finite k] in
theorem generic_root [IsDomain R] [IsIntegrallyClosed R] (i : k →+* (generic R).S)
    (nz : (m : k) ≠ 0) (x : (generic R).S) : ∃ a : (generic R).S, a ^ m = x := by
  let u := (integralClosure R (Sep R)).val.toRingHom
  let j := u.comp i
  have : NeZero (m : Sep R) := ⟨by
    rw [← map_natCast j]
    exact (map_ne_zero_iff _ j.injective).mpr nz⟩
  have pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact nz (Nat.cast_zero))
  let z : LiftRing R := x
  obtain ⟨b,hb⟩ := IsSepClosed.exists_pow_nat_eq z.val m
  have h : IsIntegral R b := IsIntegral.of_pow pos (hb.symm ▸ z.property)
  exact ⟨(⟨b,h⟩ : LiftRing R),Subtype.ext hb⟩

omit [Finite k] in
theorem Constants.ratio (H : Constants P k) (hm : 0 < m) (nz : a ≠ 0)
    {b : P.S} (e : b^m = a^m) :
    ∃ ζ : AlgebraicClosure k, ζ ^ m = 1 ∧ b = H.i ζ * a := by
  let i := algebraMap P.S (FractionRing P.S)
  let j := i.comp H.i
  have inj : Function.Injective i := IsFractionRing.injective _ _
  have ne := (map_ne_zero_iff i inj).mpr nz
  have pow : (i b / i a)^m = 1 := by
    rw [div_pow,← map_pow,e,map_pow,div_self (pow_ne_zero _ ne)]
  let p : (AlgebraicClosure k)[X] := X^m - C 1
  have z : (p.map j).IsRoot (i b / i a) := by simp [IsRoot.def,p,pow]
  obtain ⟨ζ,hζ⟩ := (IsAlgClosed.splits p).mem_range_of_isRoot (X_pow_sub_C_ne_zero hm _) z
  refine ⟨ζ,j.injective ?_,inj ?_⟩
  · rw [map_pow,hζ,pow,map_one]
  rw [map_mul,← show j ζ = i (H.i ζ) from rfl,hζ,div_mul_cancel₀ _ ne]

theorem Constants.root_power (hm : 0 < m) (nz : a ≠ 0) (g : H.degree.ker)
    (e : g.val • (a^m) = a^m) : g.val ^ m • a = a := by
  obtain ⟨ζ,hζ,t⟩ := H.ratio hm nz ((smul_pow' g.val a m).symm.trans e)
  have fix : g.val • H.i ζ = H.i ζ := by
    rw [← H.acts,show H.degree g.val = 1 from g.property,map_one]
    rfl
  have eq (d : ℕ) : g.val^d • a = H.i ζ ^ d * a := by
    induction d with
    | zero => rw [pow_zero,pow_zero,one_smul,one_mul]
    | succ d ih =>
      rw [pow_succ',mul_smul,ih,smul_mul',smul_pow',fix,t,pow_succ,mul_assoc]
  rw [eq,← map_pow,hζ,map_one,one_mul]

include H in
omit [Finite k] in
theorem Constants.fixed_at (hm : 0 < m) (nz : a ≠ 0)
    {L : Type} [Field L] (y : P.S →+* L)
    {b : P.S} (e : b^m = a^m) (eq : y b = y a) (ne : y a ≠ 0) : b = a := by
  obtain ⟨ζ,_,rfl⟩ := H.ratio hm nz e
  have t : y (H.i ζ) = 1 := by
    rw [map_mul] at eq
    exact mul_right_cancel₀ ne (eq.trans (one_mul _).symm)
  have w : ζ = 1 := (y.comp H.i).injective (t.trans (map_one _).symm)
  rw [w,map_one,one_mul]

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
