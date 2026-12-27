/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:51:42 +08:00
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Support of graded surgery sums

The summand includes the quantum dimension factors. The input is a change
of colours which preserves degrees and multiplies the summand by the
character of the discrepancy in one row of the characteristic equations.
It forces all noncharacteristic sectors to vanish. A common normalization
factor can be applied before summing over the characteristic degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open scoped Classical

variable {ι G X k : Type*} [Fintype ι] [CommGroup G] [Fintype X] [Field k]

/-- Characteristic equation for meridian values of a surgery presentation.
For the identity element this is the cohomological constraint. -/
def IsCharacteristic (A : Matrix ι ι ℤ) (c : G) (y : ι → G) : Prop :=
  ∀ i, ∏ j, y j ^ A i j = c ^ A i i

/-- The part of the sum with specified degree on every component. -/
def sector (d : X → ι → G) (F : X → k) (y : ι → G) : k :=
  ∑ x, if d x = y then F x else 0

variable {d : X → ι → G} {F : X → k} {A : Matrix ι ι ℤ} {c : G} {y : ι → G}

omit [CommGroup G] [Fintype ι] in
/-- A symmetry with nontrivial scalar on a fixed degree forces cancellation. -/
theorem fiber_eq_zero_of_perm {Y : Type*} [DecidableEq Y] {d : X → Y} {y : Y}
    (σ : Equiv.Perm X) (hσ : ∀ x, d (σ x) = d x)
    {a : k} (ha : a ≠ 1) (hf : ∀ x, d x = y → F (σ x) = a * F x) :
    (∑ x, if d x = y then F x else 0) = 0 := by
  have h : a * (∑ x, if d x = y then F x else 0) =
      1 * (∑ x, if d x = y then F x else 0) := by
    rw [one_mul, Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp σ (fun x => if d x = y then F x else 0))
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : d x = y
    · simp only [hσ, he, ite_true, hf x he]
    · simp [hσ, he]
  exact (mul_eq_mul_right_iff.mp h).resolve_left ha

/-- A change of colour at each component for each grading character.
The denominator compensates for the twist at the chosen component. -/
def HasCharacterSymmetry (A : Matrix ι ι ℤ) (c : G) (d : X → ι → G) (F : X → k) : Prop :=
  ∀ (i : ι) (χ : G →* kˣ), ∃ σ : Equiv.Perm X, (∀ x, d (σ x) = d x) ∧
    ∀ x, F (σ x) = (χ ((∏ j, d x j ^ A i j) / (c ^ A i i)) : k) * F x

theorem HasCharacterSymmetry.characteristic [Finite G] [IsAlgClosed k] [CharZero k]
    (h : HasCharacterSymmetry A c d F) (hy : sector d F y ≠ 0) :
    IsCharacteristic A c y := by
  intro i
  apply (CommGroup.forall_apply_eq_apply_iff G (M := k)).mp
  intro χ
  obtain ⟨σ,hσ,hf⟩ := h i χ
  by_contra hn
  apply hy
  refine fiber_eq_zero_of_perm σ hσ (F := F) (y := y) (a := (χ ((∏ j, y j ^ A i j) / (c ^ A i i)) : k))
    (fun he => hn (div_eq_one.mp ((map_div χ _ _).symm.trans (Units.ext he)))) ?_
  rintro x rfl
  exact hf x

/-- Resolve an ungraded sum into sectors, using only its support. -/
theorem sum_eq_sum_sectors [Fintype G] [DecidableEq ι]
    (hs : ∀ y, sector d F y ≠ 0 → IsCharacteristic A c y) (b : k) :
    b * ∑ x, F x = ∑ y with IsCharacteristic A c y, b * sector d F y := by
  rw [← Finset.mul_sum]
  congr 1
  have hall : ∑ y, sector d F y = ∑ x, F x := by
    simp only [sector]
    rw [Finset.sum_comm]
    simp
  rw [← hall]
  exact (Finset.sum_subset (Finset.filter_subset _ _) (by
    intro y hy hn
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hy, hs y hne⟩))).symm

theorem HasCharacterSymmetry.decomposition [Fintype G] [DecidableEq ι]
    [IsAlgClosed k] [CharZero k] (h : HasCharacterSymmetry A c d F) (b : k) :
    b * ∑ x, F x = ∑ y with IsCharacteristic A c y, b * sector d F y :=
  sum_eq_sum_sectors (fun _ => h.characteristic) b

end CatLib.ModularFunctor.GradedSurgery
