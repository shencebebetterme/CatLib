/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:43:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FibonacciPairs

/-! # A quadratic divisibility test on one surviving Fibonacci pair

Left multiplication by the Fibonacci simple supplies a second relation,
even if the given relation is not itself a product. Eliminate the partner
using the integral quadratic norm, without dividing in the residue ring.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Tower IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
variable {t : ℂ} {x y : SimpleClass C}
open Finset
local notation "M" => simpleFusionMatrix ℂ
variable {a : SimpleClass C}
open PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}
namespace FibonacciLoop

theorem diagonals (h : FibonacciLoop a) (x : I) :
    M a x x + M a (h.mate x) (h.mate x) = 1 := by
  have e := congrArg (fun A : Matrix I I ℤ => A (h.mate x) x) h.matrix
  change (M a * M a) (h.mate x) x = (1 + M a) (h.mate x) x at e
  rw [Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply_ne (h.ne x),zero_add,
    ← add_sum_erase _ _ (mem_univ x),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h.ne x,mem_univ _⟩)] at e
  have zero : ∑ i ∈ (univ.erase x).erase (h.mate x), M a (h.mate x) i * M a i x = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    rw [(h.unique x).choose_spec.2.2 i (mem_erase.mp hi).1 ne,mul_zero]
  rwa [zero,add_zero,h.edge,one_mul,mul_one] at e

theorem transform (h : FibonacciLoop a) (r : I → ℤ) (x : I) :
    (∑ i, r i • product a i) x = M a x x * r x + r (h.mate x) := by
  have sym := simpleFusionMatrix_dual ℂ a
  rw [h.dual] at sym
  have rev (i : I) : product a i x = M a i x :=
    congrArg (fun A : Matrix I I ℤ => A x i) sym
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rev]
  rw [← add_sum_erase _ _ (mem_univ x),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨h.ne x,mem_univ _⟩)]
  have zero : ∑ i ∈ (univ.erase x).erase (h.mate x), r i * M a i x = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    rw [(h.unique x).choose_spec.2.2 i (mem_erase.mp hi).1 ne,mul_zero]
  rw [zero,add_zero,h.edge,mul_one,mul_comm (r x)]

def pairNorm (h : FibonacciLoop a) (r : I → ℤ) (x : I) : ℤ :=
  r x ^ 2 + (M a (h.mate x) (h.mate x) - M a x x) * r x * r (h.mate x) - r (h.mate x) ^ 2

theorem pair_dvd (h : FibonacciLoop a) (test : Test V l) (hit : x ∈ V)
    {r : I → ℤ} (rel : Relation V r)
    (onlyPair : ∀ j ∈ V, j ≠ x → j ≠ h.mate x → r j = 0) :
    (l : ℤ) ∣ h.pairNorm r x := by
  have t := (rel.smul (r x + M a (h.mate x) (h.mate x) * r (h.mate x))).add
    ((rel.left a).smul (-r (h.mate x)))
  apply test.singles x hit
  have s := t.isolate (y := x) (by
    intro j hj ne
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.transform]
    by_cases eq : j = h.mate x
    · rw [eq,h.involutive x]
      ring
    have jx : h.mate j ≠ x := fun e => eq (by rw [← e,h.involutive j])
    rw [onlyPair j hj ne eq,onlyPair _ ((h.support test j).mpr hj) jx
      (h.involutive.injective.ne ne)]
    ring)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.transform] at s
  convert s using 2
  unfold pairNorm
  ring

variable {b : SimpleClass C}
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)

theorem lower (h : FibonacciLoop a) (j : I) :
    M a j j = 0 ∨ M a (h.mate j) (h.mate j) = 0 := by
  have eq := h.diagonals j
  have nn : 0 ≤ M a j j := Int.natCast_nonneg (N a.rep j.rep j.rep)
  have pos : 0 ≤ M a (h.mate j) (h.mate j) :=
    Int.natCast_nonneg (N a.rep (h.mate j).rep (h.mate j).rep)
  omega

theorem mate_stage (h : FibonacciLoop a) {n : ℕ} (hb : b ∈ T n) : h.mate b ∈ T n := by
  apply (closed_stage (B) n).mul (h.stage n) hb
  apply (Perron.occurs ..).mpr
  exact Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp ((h.edge b).trans_ne one_ne_zero))

theorem mate_row (h : FibonacciLoop a) (lo : M a b b = 0) (x j : I) :
    product (h.mate b) x j = M a j j * product b x j + product b x (h.mate j) := by
  rw [← h.transform]
  have e : M a * M b = M (h.mate b) := by
    rw [simpleFusionMatrix_mul]
    change (∑ i, M a i b • M i) = _
    rw [sum_eq_single (h.mate b),h.edge,one_smul]
    · intro i _ ne
      by_cases eq : i = b
      · rw [eq,lo,zero_smul]
      rw [(h.unique b).choose_spec.2.2 i eq ne,zero_smul]
    simp
  change M (h.mate b) j x = _
  rw [← e,Matrix.mul_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem vanish_small (h : FibonacciLoop a) (test : Test V l) (hit : y ∈ V)
    (lo : M a y y = 0) {r : I → ℤ} (rel : Relation V r)
    (onlyPair : ∀ j ∈ V, j ≠ y → j ≠ h.mate y → r j = 0)
    (bounds : -1 ≤ r y ∧ r y ≤ 1 ∧ -1 ≤ r (h.mate y) ∧ r (h.mate y) ≤ 1) :
    r y = 0 ∧ r (h.mate y) = 0 := by
  have dvd := h.pair_dvd test hit rel onlyPair
  have hi := h.diagonals y
  rw [lo,zero_add] at hi
  rw [pairNorm,lo,hi] at dvd
  have no := (Nat.prime_iff_prime_int.mp test.prime).not_dvd_one
  have neg : ¬ (l : ℤ) ∣ -1 := by simpa using no
  obtain ⟨a₁,a₂,b₁,b₂⟩ := bounds
  generalize r y = i, r (h.mate y) = j at *
  interval_cases i <;> interval_cases j <;> norm_num at dvd ⊢ <;> contradiction

end FibonacciLoop
end CatLib.Frobenius.DeligneExchange
