/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:20:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteObstruction
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

/-! # Cancellation and matrix coefficients modulo the square of an ideal

A quotient in which every nonzero element divides the image of D
detects vanishing of a factor of D modulo the square of the kernel.
For an eigenvector common to a matrix and its transpose, the two
mixed sums can be computed from the coordinates in the kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.Residue
open Finset
open scoped Classical
set_option maxHeartbeats 700000
variable {A R : Type*} [CommRing A] [CommRing R] (v : A →+* R)

theorem cancel_square [IsDedekindDomain A] (onto : Function.Surjective v)
    {D a : A} (hd : v D ≠ 0) (soc : ∀ r : R, r ≠ 0 → r ∣ v D)
    (h : a * D ∈ RingHom.ker v * RingHom.ker v) : v a = 0 := by
  by_contra miss
  let J := RingHom.ker v
  let U := J ⊔ Ideal.span {D}
  have ju : J ≤ U := le_sup_left
  have du : D ∈ U := Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton D))
  have no : D ∉ J := hd
  have ne : U ≠ 0 := by
    intro e
    exact no ((show U ≤ J from e ▸ bot_le) du)
  obtain ⟨b,eq⟩ := soc _ miss
  obtain ⟨c,rfl⟩ := onto b
  have dj : D - a*c ∈ J := by
    change v (D - a*c) = 0
    rw [map_sub,map_mul,eq,sub_self]
  have dd : D*D ∈ U*J := by
    have hc := (U*J).mul_mem_left c (show a*D ∈ U*J from
      (show J*J ≤ U*J from mul_le_mul_left ju _) h)
    convert (U*J).add_mem (Ideal.mul_mem_mul du dj) hc using 1
    ring
  have same : U*U = U*J := by
    refine le_antisymm (Ideal.mul_le.mpr ?_) (mul_le_mul_right ju _)
    intro r hr s hs
    obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨t,ht,z,hz,rfl⟩ := Submodule.mem_sup.mp hs
    obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [mul_add,add_mul _ _ (D*y)]
    apply (U*J).add_mem (Ideal.mul_mem_mul hr ht)
    apply (U*J).add_mem
    · rw [mul_comm u]
      exact Ideal.mul_mem_mul (U.mul_mem_right y du) hu
    convert (U*J).mul_mem_left (x*y) dd using 1
    ring
  exact no ((mul_left_cancel₀ ne same : U = J) ▸ du)


theorem square_mass {ι : Type*} (S T : Finset ι) (u : ι → A) (M : ι → ι → A) (a : A)
    (row : ∀ i ∈ S, ∑ j ∈ T, M i j * u j = a * u i)
    (col : ∀ j ∈ T, ∑ i ∈ S, M i j * u i = a * u j)
    (zero : ∀ i ∈ S, v (u i) ≠ 0 → ∀ j ∈ T, v (u j) ≠ 0 → M i j = 0) :
    a * ∑ i ∈ S, u i ^ 2 ∈ RingHom.ker v * RingHom.ker v := by
  let J := RingHom.ker v
  let b := fun i => if v (u i) = 0 then u i else 0
  have inside (i) : b i ∈ J := by
    unfold b
    split
    · assumption
    exact J.zero_mem
  have expand (i) (hi : i ∈ S) (j) (hj : j ∈ T) :
      M i j * u j * u i =
      M i j * u j * b i + M i j * u i * b j - M i j * (b i * b j) := by
    by_cases h : v (u i) = 0
    · rw [show b i = u i from ite_eq_left h]
      ring
    by_cases k : v (u j) = 0
    · rw [show b j = u j from ite_eq_left k]
      ring
    simp [zero i hi h j hj k]
  have inside' (i) : a * u i * b i ∈ J*J := by
    by_cases h : v (u i) = 0
    · exact Ideal.mul_mem_mul (J.mul_mem_left a (show u i ∈ J from h)) (inside i)
    simp [b,h]
  have full : a * ∑ i ∈ S, u i ^ 2 = ∑ i ∈ S, ∑ j ∈ T, M i j * u j * u i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_mul,row i hi,sq,mul_assoc]
  rw [full]
  have exp := sum_congr (s₁ := S) (s₂ := S) rfl (fun i hi =>
    sum_congr (s₁ := T) (s₂ := T) rfl (fun j hj => expand i hi j hj))
  rw [exp]
  simp only [sum_sub_distrib,sum_add_distrib]
  refine (J*J).sub_mem ((J*J).add_mem ?_ ?_) ?_
  · apply (J*J).sum_mem
    intro i hi
    rw [← sum_mul,row i hi]
    exact inside' i
  · rw [sum_comm]
    apply (J*J).sum_mem
    intro j hj
    rw [← sum_mul,col j hj]
    exact inside' j
  exact (J*J).sum_mem fun i _ => (J*J).sum_mem fun j _ =>
    (J*J).mul_mem_left _ (Ideal.mul_mem_mul (inside i) (inside j))

end CatLib.Frobenius.Tower.Residue
