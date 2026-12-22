/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 16:18:59 +08:00
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Specializing equalities of cyclotomic integers to finite fields -/

@[expose] public section
namespace CatLib.WZW.CyclotomicReduction
open Polynomial
variable {n m : ℕ}

theorem specialize {u : ℂ} (hu : IsPrimitiveRoot u m) (hm : 0 < m)
    {R : Type*} [CommRing R] [IsDomain R] {v : R} (hv : IsPrimitiveRoot v m)
    (f : ℤ[X]) (h : aeval u f = 0) : aeval v f = 0 := by
  obtain ⟨g,rfl⟩ := minpoly.isIntegrallyClosed_dvd (hu.isIntegral hm) h
  rw [← cyclotomic_eq_minpoly hu hm,map_mul,← eval_map_algebraMap,map_cyclotomic,
    show eval v (cyclotomic m R) = 0 from hv.isRoot_cyclotomic hm,zero_mul]

def pairs (h : Fin n → ℕ) (m : ℕ) {R : Type*} [CommRing R] (q : R) : R :=
  (List.ofFn fun j => q ^ h j + q ^ (m - h j)).sum

theorem pairs_map (h : Fin n → ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) : f (pairs h m x) = pairs h m (f x) := by
  simp [pairs,Fin.sum_ofFn,map_sum]

theorem aeval_pairs (h : Fin n → ℕ) {T : Type*} [CommRing T] (y : T) (q : ℤ[X]) :
      aeval y (pairs h m q) = pairs h m (aeval y q) := pairs_map (m := m) h (aeval y).toRingHom q

theorem square {u : ℂ} (hu : IsPrimitiveRoot u m) (hm : 0 < m)
    {R : Type*} [CommRing R] [IsDomain R] {v : R} (hv : IsPrimitiveRoot v m)
    (h : Fin n → ℕ) (σ : ℂ ≃+* ℂ) {e : ℕ} (g : σ u = u ^ e)
    (s : σ (pairs h m u ^ 2) = pairs h m u ^ 2) :
    pairs h m (v ^ e) ^ 2 = pairs h m v ^ 2 := by
  rw [map_pow,← RingEquiv.coe_toRingHom,pairs_map] at s
  change pairs h m (σ u) ^ 2 = _ at s
  rw [g] at s
  have r := specialize hu hm hv (pairs h m (X ^ e) ^ 2 - pairs h m X ^ 2) (by
    rw [map_sub,map_pow,map_pow,aeval_pairs,aeval_pairs,map_pow,aeval_X,sub_eq_zero]; exact s)
  rwa [map_sub,map_pow,map_pow,aeval_pairs,aeval_pairs,map_pow,aeval_X,sub_eq_zero] at r

end CatLib.WZW.CyclotomicReduction
