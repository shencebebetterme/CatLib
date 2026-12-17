/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:45:36 +08:00
-/
module

public import CatLib.FusionRing.CompleteCharacters
public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.FusionRing.BasedRingPowers
public import CatLib.FusionRing.Dimension.RegularCharacter

/-! # The Burnside–Brauer criterion for a commutative based ring

A character value with a singleton fiber cannot be hidden by cancellation
in all the moments of a row. Eliminating one other value at each step gives
the bound by the number of distinct character values.
See Burciu, arXiv:1503.04601, Theorem 3.9.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace CatLib

variable {I : Type*} [Fintype I]

/-- Isolate one weight by successively subtracting multiples of adjacent
moments. The other weights need not be nonzero. -/
theorem exists_nonzero_moment_of_isolated {K : Type*} [Field K]
    (v w : I → K) (a : I) (ha : w a ≠ 0) (iso : ∀ i, v i = v a → i = a) :
    ∃ n : ℕ, n < (Finset.univ.image v).card ∧ ∑ i, w i * v i ^ n ≠ 0 := by
  let S := (Finset.univ.image v).erase (v a)
  have aux (s : Finset K) (hs : v a ∉ s) (b : I → K) (hb : b a ≠ 0)
      (supp : ∀ i, i ≠ a → b i ≠ 0 → v i ∈ s) :
      ∃ n : ℕ, n ≤ s.card ∧ ∑ i, b i * v i ^ n ≠ 0 := by
    induction s using Finset.induction_on generalizing b with
    | empty =>
      refine ⟨0, le_rfl, ?_⟩
      rw [Finset.sum_eq_single a]
      · simpa using hb
      · intro i _ h
        rw [show b i = 0 from Classical.byContradiction fun p => Finset.notMem_empty _ (supp i h p), zero_mul]
      · simp
    | @insert z s hz ih =>
      rw [Finset.mem_insert, not_or] at hs
      obtain ⟨n, hn, ne⟩ := ih hs.2 (fun i => b i * (v i - z))
        (mul_ne_zero hb (sub_ne_zero.mpr hs.1)) (by
          intro i hi h
          exact (Finset.mem_insert.mp (supp i hi (left_ne_zero_of_mul h))).resolve_left
            (fun e => h (by simp [e])))
      rw [Finset.card_insert_of_notMem hz]
      by_cases p : ∑ i, b i * v i ^ n = 0
      · refine ⟨n+1, Nat.succ_le_succ hn, ?_⟩
        intro q
        apply ne
        calc
          _ = ∑ i, (b i * v i ^ (n+1) - z * (b i * v i ^ n)) :=
            Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, p, q, mul_zero, sub_zero]
      · exact ⟨n, hn.trans (Nat.le_succ _), p⟩
  obtain ⟨n, hn, ne⟩ := aux S (Finset.notMem_erase _ _) w ha
    (fun i hi _ => Finset.mem_erase.mpr ⟨mt (iso i) hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  exact ⟨n, lt_of_le_of_lt hn (Finset.card_erase_lt_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ a))), ne⟩

namespace BasedRingData
variable {A : Type*} [Ring A] (B : BasedRingData I A)

/-- Burciu's kernel is trivial when only the dimension character takes
the Frobenius–Perron value at the specified element. -/
def HasTrivialCharacterKernel (x : A) : Prop :=
  ∀ χ : A →+* ℂ, χ x = (B.fpDim x : ℂ) → ∀ y, χ y = (B.fpDim y : ℂ)

/-- Each basis element occurs before the number of distinct values of
the complete character table at `x`. -/
theorem exists_power_of_trivial_kernel_table (hu : B.IsUnital) (x : A)
    (h : B.HasTrivialCharacterKernel x) (χ : I → A →+* ℂ) (inj : Function.Injective χ) (i : I) :
    ∃ n : ℕ, n < (Finset.univ.image fun j => χ j x).card ∧ B.basis.repr (x ^ n) i ≠ 0 := by
  have ht := B.isTransitive_of_unital hu
  let d := Complex.ofRealHom.comp (B.fpDimRingHom hu ht)
  obtain ⟨a, ha⟩ := characters_exhaustive B.basis χ inj rfl d
  let w (j : I) := star (χ j (B.basis i)) / (B.rowMass (χ j) : ℂ)
  have nz : w a ≠ 0 := by
    apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (B.rowMass_pos hu _).ne')
    rw [ha, star_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (B.fpDim_basis_pos hu ht i).ne'
  have iso (j) (e : χ j x = χ a x) : j = a := by
    apply inj
    rw [ha] at e ⊢
    exact RingHom.ext (h (χ j) e)
  obtain ⟨n, hn, ne⟩ := exists_nonzero_moment_of_isolated (fun j => χ j x) w a nz iso
  refine ⟨n, hn, fun z => ne ?_⟩
  obtain ⟨e, he⟩ := hu
  have col := B.basisCoeff_eq_character_sum χ inj (fun j => B.character_star ⟨e, he⟩ (χ j))
    e he i (x ^ n)
  rw [z, Int.cast_zero] at col
  simpa only [map_pow, w, div_mul_eq_mul_div, rowMass] using col.symm

/-- The rank bound in the Burnside–Brauer theorem. -/
theorem exists_power_of_trivial_kernel (hu : B.IsUnital) (comm : ∀ a b : A, a * b = b * a)
    (x : A) (h : B.HasTrivialCharacterKernel x) (i : I) :
    ∃ n : ℕ, n < Fintype.card I ∧ B.basis.repr (x ^ n) i ≠ 0 := by
  let : CommRing A := { (inferInstance : Ring A) with mul_comm := comm }
  obtain ⟨χ, inj⟩ := B.exists_complex_characters
  obtain ⟨n, hn, ne⟩ := B.exists_power_of_trivial_kernel_table hu x h χ inj i
  exact ⟨n, lt_of_lt_of_le hn (Finset.card_image_le.trans_eq Finset.card_univ), ne⟩

end BasedRingData
end CatLib
