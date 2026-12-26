/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionRing.PerronFrobenius.LeftMul
public import CatLib.RingTheory.FrobeniusPerronDim

@[expose] public section
/-! # Frobenius–Perron dimensions in `ℤ₊`-rings: the basic theorems -/

open Module Matrix

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- The Frobenius–Perron dimension of a basis element is its `perronEigenvalue`. -/
theorem FPdim_basis (b : Basis ι ℤ A) (i : ι) : FPdim b (b i) = perronEigenvalue (b i) := by
  simp [FPdim]

/-- The Frobenius–Perron dimension of a basis element is the supremum of the eigenvalues `≥ 0`
of its left multiplication on `ℝ ⊗ A`. -/
theorem FPdim_basis_eq_sSup (b : Basis ι ℤ A) (i : ι) :
    FPdim b (b i) = sSup {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r} :=
  FPdim_basis b i

/-- **The Frobenius–Perron dimension is multiplicative** in a transitive ring with a finite
`ℤ₊`-basis. -/
theorem FPdim_mul [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (x y : A) : FPdim b (x * y) = FPdim b x * FPdim b y :=
  PerronMap.map_mul b hb ht (FPdim b) (FPdim_basis_eq_sSup b) x y

/-- **The Frobenius–Perron dimension of `1` is `1`** in a transitive ring with a finite nonempty
`ℤ₊`-basis. -/
theorem FPdim_one [Finite ι] [Nonempty ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) : FPdim b 1 = 1 :=
  PerronMap.map_one b hb ht (FPdim b) (FPdim_basis_eq_sSup b)

/-- The Frobenius–Perron dimension of a transitive ring with a finite nonempty `ℤ₊`-basis, as a
ring homomorphism to the reals. -/
noncomputable def FPdimHom [Finite ι] [Nonempty ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) : A →+* ℝ :=
  { FPdim b with
    map_one' := FPdim_one b hb ht
    map_mul' := FPdim_mul b hb ht }

/-- **Basis elements have Frobenius–Perron dimension at least `1`** in a transitive ring with a
finite `ℤ₊`-basis. -/
theorem one_le_FPdim_basis [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (i : ι) : 1 ≤ FPdim b (b i) :=
  PerronMap.one_le_basis b hb ht (FPdim b) (FPdim_basis_eq_sSup b) i

/-- **Uniqueness of the dimension character.**  In a transitive ring with a finite `ℤ₊`-basis, a
ring homomorphism to the reals with values `≥ 0` on the basis is the Frobenius–Perron
dimension. -/
theorem FPdim_eq_of_ringHom_nonneg [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (χ : A →+* ℝ) (hχ : ∀ i, 0 ≤ χ (b i)) (x : A) :
    FPdim b x = χ x :=
  PerronMap.eq_of_ringHom_nonneg b hb ht (FPdim b) (FPdim_basis_eq_sSup b) χ hχ x

/-- **The Frobenius–Perron dimension of an element with coordinates `≥ 0`** in a transitive ring
with a finite nonempty `ℤ₊`-basis is the largest eigenvalue `≥ 0` of its left multiplication. -/
theorem FPdim_eq_perronEigenvalue [Finite ι] [Nonempty ι] (b : Basis ι ℤ A)
    (hb : IsZPlusBasis b) (ht : IsTransitiveZPlusRing b) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) :
    FPdim b x = perronEigenvalue x :=
  PerronMap.eq_sSup_of_nonneg b hb ht (FPdim b) (FPdim_basis_eq_sSup b) hx

/-- **Invariance under anti-automorphisms.**  In a transitive ring with a finite `ℤ₊`-basis, the
Frobenius–Perron dimension is invariant under every additive map `σ` that reverses products,
fixes `1` and sends basis elements to basis elements. -/
theorem FPdim_antiHom [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (ht : IsTransitiveZPlusRing b) (σ : A →+ A) (h1 : σ 1 = 1)
    (hmul : ∀ x y, σ (x * y) = σ y * σ x) (hσ : ∀ i, ∃ j, σ (b i) = b j) (x : A) :
    FPdim b (σ x) = FPdim b x :=
  PerronMap.antiHom b hb ht (FPdim b) (FPdim_basis_eq_sSup b) σ h1 hmul hσ x

end ZPlusRingB
