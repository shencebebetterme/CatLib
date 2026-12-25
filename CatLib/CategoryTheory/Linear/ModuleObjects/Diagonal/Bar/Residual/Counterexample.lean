/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:55:59 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Orbit
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Fibre


/-! # An infinite collapse in the actual fibre of Proposition 4

All the classes below are products of adjacent primitives. They are
linearly independent, yet a constant gauge identifies each one with
the next. The full fibre admits no addition making the comparison additive.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Residual
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable (k : Type u) [CommRing k]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
open CatLib.Cosimplicial
local notation "A" => Free k
local notation "V" => Tangent.H (powerAlgebra (forget k (Free k) (Ground k)) k) 2

/-- A family in the cohomology of the actual powers of the forgetful functor. -/
def family (n : ℕ) : V := pairClass (orbit k n) (orbit k (n+1))

/-- A linear retraction onto each coordinate separately. -/
def coordinate (i : ℕ) : (V) →ₗ[k] k := (detect k i).comp (powerAlternate k (A))

theorem coordinate_family (i j : ℕ) :
    coordinate k i (family k j) = if j = i then 1 else 0 := by
  rw [coordinate, LinearMap.comp_apply, family, powerAlternate_pair, detect_alternation]

theorem independent : LinearIndependent k (family k) :=
  LinearIndependent.of_pairwise_dual_eq_zero_one _ (coordinate k)
    (fun i j h => by simp [coordinate_family, h.symm])
    (fun i => by simp [coordinate_family])

theorem same_point (n : ℕ) :
    toFull k (A) (family k n) = toFull k (A) (family k 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (same_class (mover k) (orbit k n) (orbit k (n+1))).symm.trans ih

variable [Nontrivial k]

theorem different (i j : ℕ) (h : i ≠ j) : family k i ≠ family k j :=
  (independent k).injective.ne h

/-- Proposition 4 fails already in degree two, over every nonzero commutative ring. -/
theorem counterexample : ¬ Function.Injective (toFull k (A)) :=
  fun p => different k 1 0 (by decide) (p (same_point k 1))

theorem no_addition :
    ¬ ∃ add : Full k (A) → Full k (A) → Full k (A),
      ∀ x y : V, toFull k (A) (x + y) = add (toFull k (A) x) (toFull k (A) y) := by
  rintro ⟨add, h⟩
  apply different k 1 0 (by decide)
  apply sub_eq_zero.mp
  apply (comparison_zero _).mp
  rw [sub_eq_add_neg, h, same_point, ← h, add_neg_cancel]

end CatLib.ModuleObjects.Diagonal.Bar.Residual
