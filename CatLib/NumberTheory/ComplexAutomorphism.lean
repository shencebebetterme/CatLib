/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import CatLib.NumberTheory.CyclotomicProjection
public import CatLib.NumberTheory.FixedIntegers

@[expose] public section

/-!
# Fixed field of the automorphism group of ℂ

For algebraic elements use extension of automorphisms of the algebraic
closure. For transcendental elements translate a transcendence basis.
-/

open MvPolynomial

/-- An automorphism of the polynomial ring on a transcendence basis of an algebraically closed
field extends to an automorphism of the field. -/
theorem exists_ringEquiv_aeval_of_isTranscendenceBasis {F L ι : Type*} [Field F] [Field L]
    [Algebra F L] [IsAlgClosed L] (v : ι → L) (hv : IsTranscendenceBasis F v)
    (φ : MvPolynomial ι F ≃+* MvPolynomial ι F) :
    ∃ σ : L ≃+* L, ∀ p : MvPolynomial ι F, σ (aeval v p) = aeval v (φ p) := by
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let e : Algebra.adjoin F (Set.range v) ≃+* Algebra.adjoin F (Set.range v) :=
    hv.1.aevalEquiv.symm.toRingEquiv.trans (φ.trans hv.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv L L e, fun p => ?_⟩
  rw [← hv.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
    ← hv.1.algebraMap_aevalEquiv]
  congr 1
  simp [e]

/-- The automorphism of a polynomial ring that adds a constant to each variable. -/
noncomputable def MvPolynomial.shiftEquiv {ι F : Type*} [CommRing F] (c : ι → F) :
    MvPolynomial ι F ≃ₐ[F] MvPolynomial ι F :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (c i)) (aeval fun i => X i - C (c i))
    (by ext i; simp) (by ext i; simp)

/-- The shift automorphism sends each variable to the sum of the variable and its constant. -/
theorem MvPolynomial.shiftEquiv_X {ι F : Type*} [CommRing F] (c : ι → F) (i : ι) :
    MvPolynomial.shiftEquiv c (X i) = X i + C (c i) := by
  simp [MvPolynomial.shiftEquiv]

/-- A complex number that is not rational is moved by some field automorphism of `ℂ`. -/
theorem Complex.exists_ringEquiv_apply_ne {z : ℂ} (hz : z ∉ Set.range (algebraMap ℚ ℂ)) :
    ∃ σ : ℂ ≃+* ℂ, σ z ≠ z := by
  by_cases h : IsAlgebraic ℚ z
  · exact CatLib.exists_complex_aut_moving (mem_algebraicClosure_iff.mpr h) hz
  · -- transcendental: shift it inside a transcendence basis
    have hind : AlgebraicIndepOn ℚ id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (x := fun x : ({z} : Set ℂ) => id (x : ℂ))
        ⟨z, rfl⟩).2 h
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hind
    classical
    let i₀ : t := ⟨z, hzt rfl⟩
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_aeval_of_isTranscendenceBasis _ ht
      (MvPolynomial.shiftEquiv (fun i : t => if i = i₀ then (1 : ℚ) else 0)).toRingEquiv
    refine ⟨σ, ?_⟩
    have h1 : σ z = z + 1 := by
      simpa [MvPolynomial.shiftEquiv_X, i₀] using hσ (X i₀)
    rw [h1]
    simp

/-- A primitive `n`-th root of unity in `ℂ` is carried to any given power of itself with
exponent prime to `n` by some field automorphism of `ℂ`. -/
theorem Complex.exists_ringEquiv_apply_eq_pow {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) {u : ℕ} (hu : u.Coprime n) : ∃ σ : ℂ ≃+* ℂ, σ ζ = ζ ^ u := by
  obtain ⟨σ,hσ⟩ := CatLib.CyclotomicProjection.power_automorphism hn hu.symm
  exact ⟨σ.toRingEquiv,hσ ζ hζ.pow_eq_one⟩

/-- A complex number that is fixed by every field automorphism of `ℂ` is rational. -/
theorem Complex.mem_range_algebraMap_rat_of_forall_ringEquiv {z : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : z ∈ Set.range (algebraMap ℚ ℂ) := by
  by_contra hz
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_ne hz
  exact hσ (h σ)

/-- A complex number that is integral over `ℤ` and fixed by every field automorphism of `ℂ` is
an integer. -/
theorem Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv {z : ℂ}
    (hz : IsIntegral ℤ z) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ n : ℤ, z = n := by
  obtain ⟨m,hm⟩ := CatLib.integer_of_fixed_complex hz (fun σ => h σ.toRingEquiv)
  exact ⟨m,hm.symm⟩
