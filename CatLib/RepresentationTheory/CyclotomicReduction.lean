/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:36:30 +08:00
-/
module

public import CatLib.RepresentationTheory.LatticeReduction
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-! # The tower at a prime-power root of unity

For a primitive root of order a power of `p`, the reduction modulo
`1 - ζ` of an invariant lattice is a representation over a field of
`p` elements. The higher powers have an exact cardinality formula.
-/

public section
open Module NumberField
open scoped NumberField

variable {p a : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ (a + 1)))

namespace IsPrimitiveRoot

theorem card_quotient_one_sub_pow (m : ℕ) :
    Nat.card (𝓞 K ⧸ Ideal.span {(1 - hζ.toInteger) ^ m}) = p ^ m := by
  change Ideal.absNorm (Ideal.span {(1 - hζ.toInteger) ^ m}) = _
  rw [← Ideal.span_singleton_pow, ← neg_sub hζ.toInteger, Ideal.span_singleton_neg, map_pow,
    IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p a hζ]

theorem residue_one_sub :
    (Ideal.span {1 - hζ.toInteger}).IsPrime ∧
    Nonempty (𝓞 K ⧸ Ideal.span {1 - hζ.toInteger} ≃+* ZMod p) := by
  rw [← neg_sub hζ.toInteger, Ideal.span_singleton_neg]
  have := hζ.finite_quotient_span_sub_one
  let := Fintype.ofFinite (𝓞 K ⧸ Ideal.span {hζ.toInteger - 1})
  refine ⟨inferInstance, ⟨(ZMod.ringEquivOfPrime _ hp.out ?_).symm⟩⟩
  rw [← Nat.card_eq_fintype_card]
  exact IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p a hζ

end IsPrimitiveRoot

/-- The cardinality follows from the basis on the reduction itself. -/
theorem MonoidHom.cyclotomic_reduction {G V : Type*} [Group G] [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (ρ : G →* (V ≃ₗ[K] V)) {L : Submodule (𝓞 K) V} [Submodule.IsLattice K L]
    (hs : ∀ g, ρ g '' (L : Set V) = L) (m : ℕ) :
    let I := Ideal.span {(1 - hζ.toInteger) ^ m}
    let Q := L ⧸ I • (⊤ : Submodule (𝓞 K) L)
    ρ.HasFiniteReduction L I ∧ Nat.card Q = p ^ (m * finrank K V) := by
  let I := Ideal.span {(1 - hζ.toInteger) ^ m}
  have hi : I ≠ ⊥ := by
    simp only [I, ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero m (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hζ.zeta_sub_one_prime.ne_zero)))
  have h := ρ.finite_reduction hs I hi
  obtain ⟨b⟩ := h.2.2.2.1
  refine ⟨h, ?_⟩
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin, pow_mul,
    hζ.card_quotient_one_sub_pow]
