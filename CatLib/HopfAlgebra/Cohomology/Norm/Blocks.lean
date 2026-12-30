/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.Eval
public import CatLib.HopfAlgebra.Cohomology.Norm.Twist

@[expose] public section
open CatLib

/-!
# Products over blocks

Functionals `φ 0, φ 1, …` on the tower of height `d` join to functionals on the towers of height
`d * m`; their classes are the products of the classes.

## Main definitions

* `HopfCohomology.Augmented.blockFunctional`: the joined functional.

## Main results

* `HopfCohomology.Augmented.of_pushClass_blockFunctional`: its class.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

namespace CatLib.HopfCohomology

/-- The position `r` of the block `b`. -/
def blockIndex {d m : ℕ} (b : Fin m) (r : Fin d) : Fin (d * m) :=
  ⟨d * b + r, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _)
    ((Nat.mul_succ d b).symm.le.trans (Nat.mul_le_mul_left d b.isLt))⟩

variable {k K : Type u} [Field k] [Ring K] [HopfAlgebra k K] (R : Augmented k K) {d : ℕ}
  (φ : ℕ → (tower k R.omega (HopfCohomology.trivial k K) d ⟶ HopfCohomology.trivial k K))

namespace Augmented

/-- The functional joined from `φ 0, …, φ (m-1)`. -/
def blockFunctional : ∀ m, tower k R.omega (HopfCohomology.trivial k K) (d * m) ⟶ HopfCohomology.trivial k K
  | 0 => 𝟙 _
  | m + 1 => R.joinFunctional (blockFunctional m) (φ m)

/-- The class of a joined functional is the product of the classes. -/
theorem of_pushClass_blockFunctional (hd : Even d) : ∀ m,
    YonedaAlgebra.of (d * m) (R.pushClass (R.blockFunctional φ m)) =
      classEval (fun b => (⟨d, hd, R.pushClass (φ b)⟩ : EvenClass k K))
        (∏ b ∈ Finset.range m, MvPolynomial.X b)
  | 0 => by
    rw [Finset.prod_range_zero, map_one, YonedaAlgebra.one_def]
    exact congrArg (YonedaAlgebra.of 0) (Ext.comp_mk₀_id _)
  | m + 1 => by
    rw [Finset.prod_range_succ, mul_comm (Finset.prod _ _), map_mul, classEval_X,
      ← of_pushClass_blockFunctional hd m, EvenClass.element, YonedaAlgebra.of_mul_of]
    exact (congrArg (YonedaAlgebra.of (d * (m + 1))) (R.pushClass_joinFunctional _ _)).trans
      (YonedaAlgebra.of_comp_congr _ _ _ _)

/-- A joined functional on an iterated pure tensor. -/
theorem blockFunctional_pureOver : ∀ (m : ℕ) (p : Fin (d * m) → R.omega),
    trivialModuleEquiv k K (R.blockFunctional φ m
        (pureOver k R.omega (HopfCohomology.trivial k K) (d * m) p ((trivialModuleEquiv k K).symm 1))) =
      ∏ b : Fin m, trivialModuleEquiv k K (φ b (pureOver k R.omega (HopfCohomology.trivial k K) d
        (fun r => p (blockIndex b r)) ((trivialModuleEquiv k K).symm 1)))
  | 0, _ => by
    rw [Fin.prod_univ_zero]
    exact LinearEquiv.apply_symm_apply _ _
  | m + 1, p => by
    refine (R.joinFunctional_pureOver (R.blockFunctional φ m) (φ m) p).trans ?_
    rw [blockFunctional_pureOver m, Fin.prod_univ_castSucc]
    rfl

end Augmented

end CatLib.HopfCohomology

end
