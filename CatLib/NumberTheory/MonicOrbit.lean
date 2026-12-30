/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:57:07 +08:00
-/
module

public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Field.ZMod

/-!
# The complex orbit of a monic irreducible integer polynomial

Generalized from Ce Shen's rank-four dimension arguments in
`CatLib.Models.RankFour.DimensionOrbits`, based on Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, Table 1.
-/

@[expose] public section
namespace CatLib
open Polynomial

variable {P : ℤ[X]}

/-- In degrees two and three, the absence of a root in one prime field
certifies irreducibility. -/
theorem irreducible_small_mod_prime (mon : P.Monic) (p : ℕ) [Fact p.Prime]
    (deg : P.natDegree ∈ Finset.Icc 1 3)
    (test : ∀ x : ZMod p, eval₂ (Int.castRingHom (ZMod p)) x P ≠ 0) :
    Irreducible P := by
  apply mon.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rwa [mon.natDegree_map _]
  · intro x
    simpa only [IsRoot,eval_map] using test x

/-- Complex roots in one irreducible factor are related by an automorphism. -/
theorem complex_conjugate_of_irreducible (mon : P.Monic) (irr : Irreducible P)
    {z w : ℂ} (hz : aeval z P = 0) (hw : aeval w P = 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = w := by
  have int : IsIntegral ℤ z := ⟨_,mon,hz⟩
  have minq : P.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
    minpoly.eq_of_irreducible_of_monic
      (mon.irreducible_iff_irreducible_map_fraction_map.mp irr)
      (by rwa [aeval_map_algebraMap]) (mon.map _)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int] at minq
  have min : P = minpoly ℤ z :=
    Polynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α:=ℚ)) minq
  exact exists_complex_lift_of_minpoly_root int (min ▸ hw)

/-- The orbit contains one root per degree, counted without multiplicity. -/
theorem card_complex_roots_of_irreducible (mon : P.Monic) (irr : Irreducible P) :
    Nat.card {z : ℂ // aeval z P = 0} = P.natDegree := by
  let p := P.map (algebraMap ℤ ℚ)
  have h : Irreducible p := mon.irreducible_iff_irreducible_map_fraction_map.mp irr
  let e : {z : ℂ // aeval z P = 0} ≃ p.rootSet ℂ :=
    Equiv.subtypeEquivRight fun z => by
      rw [mem_rootSet_of_ne h.ne_zero]
      exact (congrArg (· = 0) (aeval_map_algebraMap ℚ z P)).symm.to_iff
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree h.separable (IsAlgClosed.splits _)]
  exact mon.natDegree_map _

end CatLib
