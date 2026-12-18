/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:49:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceDivisibility
public import CatLib.FusionCategory.Frobenius.ScalarKernel

/-! # Conjugates escaping the common ideal at the obstruction prime -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}

open Residue
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

def Escapes (b : ℂ) (l : ℕ) (t : ℂ) : Prop :=
  ∀ m : ℤ, IsIntegral ℤ ((m : ℂ) * t / b) → (l : ℤ) ∣ m

theorem Escapes.ne (e : Escapes b l (d x ^ 2)) (test : ScalarTest s V l b)
    (prime : l.Prime) : x ∈ V := by
  by_contra miss
  apply (Nat.prime_iff_prime_int.mp prime).not_dvd_one
  apply e
  rw [Int.cast_one,one_mul,sq,mul_div_assoc]
  exact (dim_integral C x).mul ((test.support x).mp miss)

theorem Escapes.separates {t : ℂ} (e : Escapes b l t) (test : ScalarTest s V l b)
    (hy : y ∉ V) : Escapes (d y) l t := by
  intro m ok
  apply e
  simpa only [div_mul_div_cancel₀ ((signed_weights C).nonzero y)]
    using ok.mul ((test.support y).mp hy)

theorem escapes_of_sum (test : ScalarTest s V l b) (prime : l.Prime)
    {J : Type} [Fintype J] {τ : J → (A)} {u : J → ℂ} {c : ℂ} {k : ℤ}
    (ok : ∀ j, IsIntegral ℤ (u j))
    (eq : (k : ℂ) * categoricalDimOfIso ℂ s = ∑ j, u j * τ j c)
    (hit : ¬ (l : ℤ) ∣ k) : ∃ σ : A, Escapes b l (σ c) := by
  have pp := Nat.prime_iff_prime_int.mp prime
  by_contra no
  have choose (j : J) : ∃ m : ℤ,
      IsIntegral ℤ ((m : ℂ) * τ j c / b) ∧ ¬ (l : ℤ) ∣ m := by
    by_contra! all
    exact no ⟨τ j,all⟩
  choose m hm miss using choose
  have avoid (S : Finset (J)) : ¬ (l : ℤ) ∣ ∏ j ∈ S, m j := by
    induction S using Finset.induction_on with
    | empty => simpa using pp.not_dvd_one
    | @insert j S hj ih =>
      rw [prod_insert hj]
      exact fun t => (pp.dvd_or_dvd t).elim (miss j) ih
  apply mt (fun h => pp.dvd_or_dvd h) (not_or.mpr ⟨avoid univ,hit⟩)
  apply (test.global _).mp
  rw [Int.cast_mul,mul_assoc,eq,mul_sum,sum_div]
  apply IsIntegral.sum
  intro j _
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem m (mem_univ j)
  rw [hk,Int.cast_mul]
  convert ((isIntegral_intCast k).mul (ok j)).mul (hm j) using 1
  ring


theorem Reads.escapes {z : I → ℤ} (read : Reads n x z)
    (test : ScalarTest s V l b) (prime : l.Prime) (hit : ¬ (l : ℤ) ∣ z x) :
    ∃ σ : A, Escapes b l (σ (coefficient n x z)) := by
  obtain ⟨τ,u,ok,eq⟩ := read.decompose s
  exact escapes_of_sum test prime ok eq hit

theorem escape_full (test : ScalarTest s V l b) (prime : l.Prime)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) :
    ∃ σ : A, Escapes b l (σ (d x ^ 2)) ∧
      ∀ y ∉ V, Escapes (d y) l (σ (d x ^ 2)) := by
  have hit : ¬ (l : ℤ) ∣ (Pi.single x 1 : I → ℤ) x := by
    simpa using (Nat.prime_iff_prime_int.mp prime).not_dvd_one
  obtain ⟨σ,h⟩ := (reads_full full (Pi.single x 1)).escapes test prime hit
  rw [coefficient_single] at h
  exact ⟨σ,h,fun _ hy => h.separates test hy⟩

theorem escape_missing (test : ScalarTest s V l b) (prime : l.Prime)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) (out : x ∉ V) :
    ∃ σ : A, σ (d x ^ 2) ≠ d x ^ 2 ∧ Escapes b l (σ (d x ^ 2)) ∧
      ∀ y ∉ V, Escapes (d y) l (σ (d x ^ 2)) := by
  obtain ⟨σ,h,r⟩ := escape_full test prime full
  exact ⟨σ,fun eq => out ((eq ▸ h : Escapes b l (d x ^ 2)).ne test prime),h,r⟩

def TraceTest (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (V : Set I) (l : ℕ) : Prop :=
  ∃ b : ℂ, ScalarTest s V l b ∧
    (∀ n x (z : I → ℤ), Reads n x z → ¬ (l : ℤ) ∣ z x →
      ∃ σ : A, Escapes b l (σ (coefficient n x z))) ∧
    (∀ n x, (O n x).card ≤ finrank ℚ (orbitSpan n x) →
      ∃ σ : A, Escapes b l (σ (d x ^ 2)) ∧ ∀ y ∉ V, Escapes (d y) l (σ (d x ^ 2)))

theorem trace_test (test : ScalarTest s V l b) (prime : l.Prime) :
    TraceTest s V l :=
  ⟨b,test,fun _ _ _ r h => r.escapes test prime h,fun _ _ full => escape_full test prime full⟩

end CatLib.Frobenius.Tower.OrbitDegree
