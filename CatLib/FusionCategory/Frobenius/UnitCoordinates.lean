/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:15:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftedFunctions
public import Mathlib.Algebra.Ring.GeomSum

/-! # Lifting tame roots of units and constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {r : R →+* K} {S : Subring K} {x y : R} {m n : ℕ}

def slope (x y : R) (m : ℕ) := ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)

theorem factor (x y : R) (m : ℕ) : x^m - y^m = (x-y) * slope x y m :=
  ((Commute.all x y).mul_geom_sum₂ m).symm

theorem slope_same (h : r x = r y) (m : ℕ) : r (slope x y m) = (m:K) * r y ^ (m-1) := by
  simp only [slope,map_sum,map_mul,map_pow,h,geom_sum₂_self]

theorem root_unique [IsDomain R] (h : x^m = y^m) (e : r x = r y)
    (ny : r y ≠ 0) (u : (m:K) ≠ 0) : x = y := by
  have z := factor x y m
  rw [h,sub_self] at z
  refine sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right ?_)
  intro t
  have b := slope_same e m
  rw [t,map_zero] at b
  exact mul_ne_zero u (pow_ne_zero _ ny) b.symm

omit [Fact p.Prime] in
theorem gain (red : Reduction p r) (h : (p:R)^(n+1) ∣ x-y) :
    (p:R)^(n+2) ∣ x^p - y^p := by
  have e : r x = r y := sub_eq_zero.mp (by
    rw [← map_sub,red.ker]
    exact (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h)
  rw [factor,pow_succ]
  exact mul_dvd_mul h ((red.ker _).mp (by rw [slope_same e,CharP.cast_eq_zero,zero_mul]))

theorem nat_inv (p : ℕ) [Fact p.Prime] [CharP K p] (S : Subring K) (u : (m:K) ≠ 0) : (m:K)⁻¹ ∈ S := by
  have hp := (Fact.out : p.Prime).two_le
  have h : (m:K)^p = (m:K) := by
    exact map_natCast (frobenius K p) m
  have e : (m:K)^(p-2) = (m:K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply mul_right_cancel₀ u
    rw [← pow_succ,← pow_succ,show p-2+1+1=p by omega,h,one_mul]
  exact e ▸ S.pow_mem (natCast_mem S m) (p-2)

namespace Levels

variable (L : Levels p r S)

theorem unit_root [IsDomain R] [CharZero R] (u : (m:K) ≠ 0)
    (mem : r x ∈ S) (inv : (r x)⁻¹ ∈ S) (nz : r x ≠ 0)
    (h : x^m ∈ L.regular) : x ∈ L.regular := by
  apply L.all_iff.mpr
  intro n
  induction n with
  | zero => rw [L.start]; exact Subring.mem_top _
  | succ n ih =>
    cases n with
    | zero => rw [L.first]; exact mem
    | succ n =>
      obtain ⟨b,t⟩ := L.extend ih
      let y := x + (p:R)^(n+1)*b
      have e : r y = r x := by
        simp [y,CharP.cast_eq_zero]
      have a := (L.ring (n+2)).sub_mem ((L.ring _).pow_mem t m) (L.all_iff.mp h _)
      rw [factor,add_sub_cancel_left,mul_assoc] at a
      have ma : r (b * slope y x m) ∈ S := L.last a
      have v := S.mul_mem ma (S.mul_mem (nat_inv p S u) (S.pow_mem inv (m-1)))
      rw [map_mul,slope_same e m,mul_assoc,inv_pow,← mul_inv,
        mul_inv_cancel₀ (mul_ne_zero u (pow_ne_zero _ nz)),mul_one] at v
      have mb := (L.ring (n+2)).sub_mem t (L.adjust v)
      rwa [add_sub_cancel_right] at mb

omit [Fact p.Prime] [CharP K p] in
theorem constants {B : Type} [CommRing B] (e : B →+* R)
    (res : ∀ b, r (e b) ∈ S) (perf : ∀ b, ∃ a c, b = a^p + (p:B)*c) (b : B) :
    e b ∈ L.regular := by
  apply L.all_iff.mpr
  intro n
  induction n generalizing b with
  | zero => rw [L.start]; exact Subring.mem_top _
  | succ n ih =>
    cases n with
    | zero => rw [L.first]; exact res b
    | succ n =>
      obtain ⟨a,c,rfl⟩ := perf b
      rw [map_add,map_mul,map_pow,map_natCast]
      exact (L.ring _).add_mem (L.power (ih a)) (L.mul (ih c))

end Levels

end CatLib.Frobenius.External.Companion.Specialization
