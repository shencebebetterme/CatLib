/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:02:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceEntry

/-! # Integral content of a signed dimension

Divisibility of every reduced numerator in a projection row by an
integer forces divisibility in the integer span of the orbit dimensions.
Thus a d-number squared norm can fail only at a rational square factor.
-/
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
local notation "D" => categoricalDimOfIso ℂ

theorem row_content {m : ℤ} (dv : ∀ y ∈ piece C n x, m ∣ (entry n x y).num) :
    ∃ z : I → ℤ, d x = (m : ℂ) * ∑ y ∈ O n x, (z y : ℂ) * d y := by
  obtain ⟨_,_,eq⟩ := entry_projector n x
  let S := O n x
  let q := entry n x
  let f := fun y => ((q y).den : ℤ)
  let r := ∏ y ∈ S, f y
  have cp : IsCoprime m r := IsCoprime.prod_right fun y hy =>
    (q y).isCoprime_num_den.of_isCoprime_of_dvd_left (dv y (mem_filter.mp hy).2)
  obtain ⟨u,v,bez⟩ := cp
  have coeff (y : I) (hy : y ∈ S) : ∃ c : ℤ, (r : ℂ) * (q y : ℂ) = (m : ℂ) * c := by
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem f hy
    obtain ⟨b,hb⟩ := dv y (mem_filter.mp hy).2
    refine ⟨a*b,?_⟩
    have num : (f y : ℂ) * (q y : ℂ) = ((q y).num : ℂ) := by
      dsimp [f]
      exact_mod_cast (q y).den_mul_eq_num
    rw [show r = _ from ha,Int.cast_mul,mul_right_comm,num,show (q y).num = _ from hb]
    push_cast
    ring
  choose! c hc using coeff
  refine ⟨fun y => u * (if y = x then 1 else 0) + v * c y,?_⟩
  have hit : x ∈ S := mem_filter.mpr ⟨mem_univ _,(piece_eq_iff n x x).mp rfl⟩
  have cr : (r : ℂ) * d x = (m : ℂ) * ∑ y ∈ S, (c y : ℂ) * d y := by
    calc
      _ = (r : ℂ) * ∑ y ∈ S, (q y : ℂ) * d y := congrArg ((r : ℂ) * ·) eq.symm
      _ = _ := by
        rw [mul_sum,mul_sum]
        exact sum_congr rfl fun y hy => by rw [← mul_assoc,hc y hy,mul_assoc]
  have be : (u : ℂ) * m + v * r = 1 := by exact_mod_cast bez
  have sing : (∑ y ∈ S, ((if y = x then 1 else 0 : ℤ) : ℂ) * d y) = d x := by
    rw [sum_eq_single_of_mem x hit]
    · simp
    intro y _ ne
    simp [ne]
  change _ = _ * ∑ y ∈ S, _
  simp only [Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,sing]
  linear_combination -(d x) * be + (v : ℂ) * cr

theorem content_integral {m : ℤ} (nz : m ≠ 0)
    (dv : ∀ y ∈ piece C n x, m ∣ (entry n x y).num) :
    IsIntegral ℤ (d x / m) := by
  obtain ⟨z,eq⟩ := row_content dv
  rw [eq,mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr nz)]
  exact IsIntegral.sum _ fun y _ => (isIntegral_intCast _).mul (dim_integral C y)

open Submodule.IsPrincipal

theorem multiplier_ideal (w : ℂ) :
    ∃ k : ℤ, ∀ m : ℤ, k ∣ m ↔ IsIntegral ℤ ((m : ℂ) * w) := by
  let J : Ideal ℤ :=
    { carrier := {m | IsIntegral ℤ ((m : ℂ) * w)}
      zero_mem' := by simp [isIntegral_zero]
      add_mem' := by
        intro i j hi hj
        simp only [Set.mem_ofPred_eq,Int.cast_add,add_mul] at *
        exact hi.add hj
      smul_mem' := by
        intro r i hi
        simp only [Set.mem_ofPred_eq,smul_eq_mul,Int.cast_mul,mul_assoc] at *
        exact (isIntegral_intCast r).mul hi }
  exact ⟨generator J,fun _ => (mem_iff_generator_dvd J).symm⟩

/-- The ideal of integer multipliers detects a single rational prime. -/
theorem multiplier_prime {w : ℂ} (fail : ¬ IsIntegral ℤ w) :
    ∃ l : ℕ, l.Prime ∧ ∀ m : ℤ, IsIntegral ℤ ((m : ℂ) * w) → (l : ℤ) ∣ m := by
  obtain ⟨k,hk⟩ := multiplier_ideal w
  have nu : k.natAbs ≠ 1 := by
    intro unit
    have h := (hk 1).mp (Int.isUnit_iff_natAbs_eq.mpr unit).dvd
    exact fail (by simpa using h)
  obtain ⟨l,pr,dv⟩ := Nat.exists_prime_and_dvd nu
  refine ⟨l,pr,fun m hm => ?_⟩
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact dv.trans (Int.natAbs_dvd_natAbs.mpr ((hk m).mpr hm))

theorem failure_of_dNumber (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x)))
    (fail : ¬ IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ l : ℕ, l.Prime ∧ IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (l : ℂ)^2) ∧
      ∀ n : ℕ, (∀ y ∈ piece C n x, (l : ℤ) ∣ (entry n x y).num) ∧
        ∃ z : I → ℤ, d x = (l : ℂ) * ∑ y ∈ O n x, (z y : ℂ) * d y := by
  rw [norm_eq C s,← div_pow] at fail
  obtain ⟨l,prime,all⟩ := multiplier_prime (w := D s / d x) (fun h => fail (h.pow 2))
  have dv (n : ℕ) (y : I) (hy : y ∈ piece C n x) : (l : ℤ) ∣ (entry n x y).num :=
    all _ (entry_num _ (entry_of_dNumber hy s dn))
  refine ⟨l,prime,?_,fun n => ⟨dv n,?_⟩⟩
  · rw [norm_eq C s,← div_pow]
    simpa only [Int.cast_natCast] using
      (content_integral (Int.natCast_ne_zero.mpr prime.ne_zero) (dv 0)).pow 2
  · simpa only [Int.cast_natCast] using row_content (dv n)

/-- No independence or spherical pivot is needed. -/
theorem of_primitive_dNumber (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (dn : IsDNumber (squaredNormOfIso ℂ (s x)))
    (prim : ∀ l : ℕ, l.Prime → ¬ IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (l : ℂ)^2)) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨l,p,h,_⟩ := failure_of_dNumber s dn fail
  exact prim l p h

end CatLib.Frobenius.Tower.OrbitDegree
