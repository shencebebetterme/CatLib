/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:59:18 +08:00
-/
module

public import CatLib.Classification.RankFive.DyadicCharacters
public import CatLib.FusionCategory.Sphericalization.SignPowerMoments
public import CatLib.FusionCategory.Indicators.TwoPrimaryDivisibility

/-! # Equality of ordinary and signed codegrees via the central sign

For a category of rank five with orthogonal character tables of algebraic
units and Galois permutations of order dividing five, all ordinary and
signed codegrees are paired. The dyadic moment congruences are the
multiplicity divisibilities of the central sign in the spherical cover.

This is the order-two case of the argument in §4.2 of
*Grothendieck rings of complex fusion categories: rank 5*
(Hexagon 2611.00986v3).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory BalancedCover IntrinsicSphericalization FusionCenter NumberField
open scoped CatLib.BalancedCover.Cover Classical
set_option backward.isDefEq.respectTransparency false

/-- The codegrees of an integral character table as above are nonzero,
since they remain nonzero modulo a prime above two. -/
theorem DyadicCharacterTable.codegree_ne_zero {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] [IsGalois ℚ K] {A : Matrix (Fin 5) (Fin 5) ℂ}
    {M : Fin 5 → Fin 5 → Fin 5 → ℤ} (a : DyadicCharacterTable K A M) (i : Fin 5) :
    ∑ j, A i j ^ 2 ≠ 0 := by
  obtain ⟨P,hP,two,σ,frob⟩ := exists_residue_frobenius K Nat.prime_two
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let : CharP (𝓞 K ⧸ P) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk P)];exact Ideal.Quotient.eq_zero_iff_mem.mpr two)
  exact (a.reduction (Ideal.Quotient.mk P) σ frob).2.2.2 i

/-- The ordinary and signed sectors of the spherical cover have exactly
the same multiset of formal codegrees. No hypothesis about congruences,
power moments or multiplicity divisibility is required. -/
theorem cover_codegrees_match_of_separated {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (e : Fin 5 ≃ SimpleClass C)
    (e0 : e 0 = fusionUnitClass ℂ) {A B : Matrix (Fin 5) (Fin 5) ℂ}
    (a : IntegralCharacterTable K A (fun i j l => (categoryTable ℂ e i j l : ℤ)))
    (b : IntegralCharacterTable K B (fun i j l => signedCoefficient C (e i) (e j) (e l)))
    (sep : b.Separated)
    (D E : Fin 5 → ℂ) (d : ∀ i, D i = ∑ j, A i j ^ 2) (h : ∀ i, E i = ∑ j, B i j ^ 2) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, D (π i) = E i := by
  let t (j : Fin 5) (n : ℕ) := 2 * Module.finrank ℂ
    (signObject C ⟶ tensorPowerObject (positive C (e j)) (2^n))
  have congruent (i j l) : (categoryTable ℂ e i j l : ℤ) ≡
      signedCoefficient C (e i) (e j) (e l) [ZMOD 2] :=
    (signedCoefficient_bounds C _ _ _).2.symm
  refine dyadic_codegrees_match_of_separated K a b sep congruent D E d h t ?_ ?_
  · obtain ⟨v,dvd⟩ := exists_two_pow_dvd_finrank_tensorPower
      (coverPivotal C) (coverPivotal_spherical C) (centralSign C) (centralSign_twist C)
    exact ⟨v,fun j n => dvd_mul_of_dvd_right (dvd (positive C (e j)) n) _⟩
  · intro dn en j n
    rw [ordinary_sub_signed_power_moment e e0 A B a.one b.one a.orth b.orth
      (by simpa only [Int.cast_natCast] using a.mul) b.mul D E d h
      dn en]
    simp only [t,Nat.cast_mul,Nat.cast_ofNat]

/-- When entries are algebraic units, the Frobenius orbit criterion
supplies separation automatically. -/
theorem cover_codegrees_match {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] [IsGalois ℚ K] (e : Fin 5 ≃ SimpleClass C)
    (e0 : e 0 = fusionUnitClass ℂ) {A B : Matrix (Fin 5) (Fin 5) ℂ}
    (a : DyadicCharacterTable K A (fun i j l => (categoryTable ℂ e i j l : ℤ)))
    (b : DyadicCharacterTable K B (fun i j l => signedCoefficient C (e i) (e j) (e l)))
    (D E : Fin 5 → ℂ) (d : ∀ i, D i = ∑ j, A i j ^ 2) (h : ∀ i, E i = ∑ j, B i j ^ 2) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, D (π i) = E i := by
  exact cover_codegrees_match_of_separated K e e0 a.toIntegralCharacterTable
    b.toIntegralCharacterTable b.separated D E d h

end CatLib.RankFive
