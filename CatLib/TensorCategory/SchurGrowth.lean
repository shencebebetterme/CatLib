/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:17:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SchurInvariants
public import CatLib.RepresentationTheory.SpechtDimension
public import CatLib.TensorCategory.SchurObstruction
import Mathlib.Tactic.Ring

/-! # Square Schur functors vanish in subexponential growth (EGNO 9.11.6)

Use the book's endomorphism dimension argument with a single large
irreducible representation, avoiding the classification of all irreducibles.
The square with side `2m` forces at least `(m!)^m` independent endomorphisms
if its Schur functor survives. The length bound gives at most `b^(8*m²)`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Filter AlternatingPower RectangularTableau
open scoped Topology
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Identify the left-associated power carrying the action with the
right-associated power in the growth hypothesis. -/
def tensorPowerIso (X : C) : ∀ d, obj X d ≅ tensorPowerObject X d
  | 0 => Iso.refl _
  | d+1 => ((tensorPowerIso X d) ⊗ᵢ Iso.refl X) ≪≫ β_ (tensorPowerObject X d) X

namespace HasSubexponentialGrowth

private theorem factorial_dominates_square (b : ℝ) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, b ^ (2*m*(2*m)) * b ^ (2*m*(2*m)) < (m.factorial : ℝ)^m := by
  have limit := (Real.summable_pow_div_factorial (b^8)).tendsto_atTop_zero
  filter_upwards [(tendsto_order.mp limit).2 1 zero_lt_one, eventually_gt_atTop 0] with m hm hm'
  have ha : (b^8)^m < (m.factorial : ℝ) := by
    simpa using (div_lt_iff₀ (by positivity : 0 < (m.factorial : ℝ))).mp hm
  rw [← pow_add, show 2*m*(2*m)+2*m*(2*m) = (8*m)*m by ring, pow_mul, pow_mul]
  exact pow_lt_pow_left₀ ha (by positivity) hm'.ne'

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] [Abelian C] [Linear k C]
  [LocallyFinite k C]

/-- Every action in high enough square degree annihilates the corresponding
Young symmetrizer. No semisimplicity of the category is required. -/
theorem eventually_young_eq_zero (h : HasSubexponentialGrowth C) (X : C) :
    ∀ᶠ m : ℕ in atTop, ∀ a : MonoidAlgebra k (Equiv.Perm (Box (2*m) (2*m))) →ₐ[k]
      End (obj X (2*m*(2*m))), a (young k (2*m) (2*m)) = 0 := by
  obtain ⟨b, pos, bound⟩ := h X
  filter_upwards [factorial_dominates_square b pos] with m hm
  intro a
  by_contra hn
  let d := 2*m*(2*m)
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) (tensorPowerObject X d)
  have size := s.finrank_hom_le k s
  have : Module.Finite k (End (obj X d)) := Module.Finite.equiv
    (End.linearEquiv (R := k) (X := obj X d)).symm
  have le := factorial_le_finrank a hn
  rw [(End.linearEquiv (R := k) (X := obj X d)).finrank_eq,
    (Linear.homCongr k (tensorPowerIso X d) (tensorPowerIso X d)).finrank_eq] at le
  have estimate : (m.factorial : ℝ)^m ≤ s.length * (s.length : ℝ) := by
    exact_mod_cast le.trans size
  exact hm.not_ge (estimate.trans (mul_le_mul (bound d s) (bound d s)
    (by positivity) (by positivity)))

/-- All sufficiently large even square Schur functors vanish on a fixed object. -/
theorem eventually_square_schur_isZero (h : HasSubexponentialGrowth C) (X : C) :
    ∀ᶠ m : ℕ in atTop, IsZero ((schur k (2*m) (2*m)).obj X) := by
  filter_upwards [h.eventually_young_eq_zero k X] with m hm
  apply schur_isZero_of_project_eq_zero
  rw [project, projector, map_smul, hm, smul_zero, End.zero_asHom]

/-- EGNO Proposition 9.11.6 with an explicit family of partitions.
For some positive side length the square partition gives the zero object. -/
theorem exists_square_schur_isZero (h : HasSubexponentialGrowth C) (X : C) :
    ∃ d : ℕ, 0 < d ∧ IsZero ((schur k d d).obj X) := by
  obtain ⟨m,hm,hz⟩ := ((eventually_gt_atTop 0).and
    (h.eventually_square_schur_isZero k X)).exists
  exact ⟨2*m, by positivity, hz⟩

/-- In EGNO's invariant-tensor convention, for some square partition
the diagonal action admits no nonzero invariants on any test object. -/
theorem exists_square_invariants_zero (h : HasSubexponentialGrowth C) (X : C) :
    ∃ d : ℕ, 0 < d ∧ ∀ Y : C, ∀ t : invariants k d d X Y, t = 0 := by
  obtain ⟨d,hd,hz⟩ := h.exists_square_schur_isZero k X
  exact ⟨d,hd,fun Y _ => (invariantsHom k d d X Y).injective (hz.eq_of_tgt _ _)⟩

end HasSubexponentialGrowth
end CatLib
