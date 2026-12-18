/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:56:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignedOrbitPrime

/-! # A simultaneous prime test on left and right intersections -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ
namespace SignedElimination

theorem square_scaled {V : Set I} {i : I} {a : ℤ}
    (r : Row V (a • Pi.single i 1)) :
    a^2 • M i (δ i) ∈ squareRows V := by
  have dual : Row V (a • Pi.single (δ i) 1) := by
    have h : Row V (Pi.single (δ i) 1 - Pi.single i 1) :=
      .base (Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨δ i,by rw [fusionDualClass_involutive (C := C) ℂ i]⟩))))
    simpa only [smul_sub,sub_add_cancel] using (Row.smul a h).add r
  refine Submodule.subset_span ⟨_,_,r,dual,?_⟩
  simp [product,Pi.single_apply,mul_ite,ite_mul,ite_smul,sq]

/-- The same prime has to survive any choices of left and right depths.
Each surviving coordinate can use a different multiplier. -/
theorem PrimeTest.cross_cover {V : Set I} {l : ℕ} (test : PrimeTest V l)
    (n m : ℕ) (y : I) (t : ℤ)
    (cover : ∀ i ∈ overlap n m y ∩ V, ∃ a : ℤ,
      a^2 ∣ t * k y n * k (δ y) m ∧ Row V (a • Pi.single i 1)) :
    (l : ℤ) ∣ t := by
  apply test.cross n m y
  rw [traceVector,Finset.smul_sum]
  apply Submodule.sum_mem
  intro i hi
  have diag : (fun a => M a i i) = M i (δ i) := funext fun a => (signed_square C i a).symm
  rw [diag]
  by_cases h : i ∈ V
  · obtain ⟨a,⟨b,hb⟩,r⟩ := cover i ⟨(mem_filter.mp hi).2,h⟩
    rw [hb,mul_comm,mul_smul]
    exact Submodule.smul_mem _ b (square_scaled r)
  have one := square_scaled (a := 1) (V := V) (i := i) (by rw [one_smul]; exact .missing h)
  rw [one_pow,one_smul] at one
  exact Submodule.smul_mem _ _ one

theorem PrimeTest.meets_overlap {V : Set I} {l : ℕ} (test : PrimeTest V l)
    (prime : l.Prime) (n m : ℕ) (y : I) : ∃ i ∈ overlap n m y, i ∈ V := by
  by_contra h
  have dv := test.cross_cover n m y 1 fun i hi => (h ⟨i,hi.1,hi.2⟩).elim
  exact (Nat.prime_iff_prime_int.mp prime).not_isUnit (isUnit_of_dvd_one dv)

end SignedElimination
end CatLib.Frobenius.Tower
