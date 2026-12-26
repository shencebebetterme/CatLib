/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.PerronFrobenius.ZPlusRing.
-/
module
public import CatLib.FusionRing.PerronFrobenius.LeftMul.Properties
public import CatLib.FusionRing.PerronFrobenius.ZPlusRing
public import CatLib.RingTheory.FrobeniusPerronDim.Properties

@[expose] public section
/-! # Frobenius–Perron dimensions in `ℤ₊`-rings: the basic theorems -/

open Module Matrix

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- **Basis elements have positive Frobenius–Perron dimension** in a transitive ring with a
finite `ℤ₊`-basis. -/
theorem FPdim_basis_pos [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (i : ι) : 0 < FPdim b (b i) :=
  PerronMap.basis_pos b hb ht (FPdim b) (FPdim_basis_eq_sSup b) i

/-- **Frobenius–Perron dimensions are algebraic integers**: in a transitive ring with a finite
nonempty `ℤ₊`-basis every value of `FPdim` is integral over `ℤ`. -/
theorem isIntegral_FPdim [Finite ι] [Nonempty ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (x : A) : IsIntegral ℤ (FPdim b x) :=
  PerronMap.isIntegral b hb ht (FPdim b) (FPdim_basis_eq_sSup b) x

/-- **Existence of the regular vector.**  In a transitive ring with a finite nonempty
`ℤ₊`-basis there is a vector `r` with entries `> 0` and sum `1` such that left multiplication by
every `x` and right multiplication by every `y` multiply `r` by `FPdim b x` and by `FPdim b y`:
the coordinates of a regular element. -/
theorem exists_regular_vector [Fintype ι] [DecidableEq ι] [Nonempty ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ ∑ i, r i = 1 ∧
      (∀ x, leftMulReal b x *ᵥ r = FPdim b x • r) ∧
      ∀ y, rightMulReal b y *ᵥ r = FPdim b y • r :=
  PerronMap.exists_regular_vector b hb ht (FPdim b) (FPdim_basis_eq_sSup b)

/-- The Frobenius–Perron dimension of a basis element of a finite `ℤ₊`-basis is an algebraic
integer. -/
theorem isIntegral_FPdim_basis [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b) (i : ι) :
    IsIntegral ℤ (FPdim b (b i)) :=
  PerronMap.isIntegral_basis b hb (FPdim b) (FPdim_basis_eq_sSup b) i

end ZPlusRingB
