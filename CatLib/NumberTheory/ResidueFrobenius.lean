/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:42:04 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Data.ZMod.QuotientRing

/-! # A complex automorphism inducing residue Frobenius

For a Galois number field in the complex numbers, choose one prime over
a rational prime and extend an arithmetic Frobenius to the complex field.
The resulting congruence applies simultaneously to all integral entries
of a character table.
-/

@[expose] public section
namespace CatLib
open NumberField

/-- A prime and an automorphism of the complex numbers that induces the
`p`-power map on the residue field. Ramification is allowed. -/
theorem exists_residue_frobenius (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ (p : 𝓞 K) ∈ P ∧
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x y : 𝓞 K, σ ((x : K) : ℂ) = ((y : K) : ℂ) →
        Ideal.Quotient.mk P y = Ideal.Quotient.mk P x ^ p := by
  let : NumberField K := .mk
  let : Fact p.Prime := ⟨hp⟩
  let J := Ideal.span {(p : ℤ)}
  obtain ⟨P,hP,under⟩ := J.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (by change Ideal.under ℤ (⊥ : Ideal (𝓞 K)) ≤ J;rw [Ideal.under_bot];exact bot_le)
  have mem : (p : 𝓞 K) ∈ P := by
    rw [← map_natCast (algebraMap ℤ (𝓞 K)),← Ideal.mem_under,under]
    exact Ideal.subset_span (Set.mem_singleton _)
  have card : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [under,Nat.card_congr (Int.quotientSpanEquivZMod p).toEquiv]
    simp only [Int.natAbs_natCast,Nat.card_eq_fintype_card,ZMod.card]
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  obtain ⟨τ,hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) P
  obtain ⟨σ,hσ⟩ := extend_complex_embedding K (K.val.comp τ.toAlgHom)
  refine ⟨P,hP,mem,σ,fun x y h => ?_⟩
  have eq : τ • x = y := RingOfIntegers.coe_injective
    (K.val.injective ((hσ x).symm.trans h))
  rw [← eq,← card]
  exact AlgHom.IsArithFrobAt.mk_apply hτ x

end CatLib
