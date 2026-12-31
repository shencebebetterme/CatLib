/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:38:14 +08:00
-/
import integrations.gln.GeometricSurjection
import integrations.gln.BraidComparison
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Configuration integrality

Specialization on covers supplies the comparison needed by the
companion construction for the actual configuration spaces.
The only hypotheses in the final reduction concern complex
representations of braids and the ordered boundary.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External External.Companion ColoredCoordinates ColoredBraid Sphere Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open scoped Classical
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

theorem braid_comparison {I : Type 1} {n p m : ℕ} {w : Fin n → I} {l : Type}
    [Field l] [Finite l] [Fact p.Prime] [CharP l p] (Y : RootFrame (colorExtension w l))
    (pos : 0 < n) (large : n < p) (count : n ≤ Nat.card l)
    (hm : 0 < m) (cop : ¬ p ∣ m) : BraidComparison p Y m :=
  ComplexPoints.geometric_on_covers Y pos large count hm cop

theorem braid_comparisons : BraidComparisons := by
  intro I n hn w m e hm he
  have many : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  refine (many.and_eventually ((eventually_gt_atTop n).and (eventually_gt_atTop m))).mono ?_
  rintro p ⟨prime,large,small⟩
  have fact : Fact p.Prime := ⟨prime⟩
  let l := GaloisField p e
  obtain ⟨Y⟩ := frame_exists w l
  have size : Nat.card l = p ^ e := GaloisField.card p e he.ne'
  have count : n ≤ Nat.card l := size.symm ▸ large.le.trans (Nat.le_self_pow he.ne' p)
  exact ⟨fact,l,inferInstance,inferInstance,inferInstance,Y,size,
    braid_comparison Y (by omega) large count hm (Nat.not_dvd_of_pos_of_lt hm small)⟩

theorem periodic_rigid : PeriodicRigid := braid_comparisons.periodic

/-- Stable integral span for an irreducible configuration representation
with finite determinant, finite twist orders and parabolic rigidity. -/
theorem configuration_integrality : ConfigurationIntegrality :=
  braid_comparisons.integrality

theorem theorem11_of_remaining_geometry
    (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r) : Palcoux.Theorem11 :=
  theorem11_of_braid_comparisons braid_comparisons three sec inj

/-- The finite list of local trace bounds in the ordinary paper reader. -/
theorem periodic_local_bounds : PeriodicLocalBounds :=
  configuration_iff_local.mp configuration_integrality

open CategoryTheory FusionCenter Palcoux in
/-- The three ratios in Theorem 1.1 for arbitrary object and morphism universes. -/
theorem theorem11_intrinsic_of_remaining_geometry
    (three : RemainingCenterBraids)
    (sec : ∀ r, 3 ≤ r → PentagonTests r)
    (inj : ∀ n r, 6 ≤ n → 3 ≤ r → RemainingBoundary n r)
    {C : Type*} [Category* C] [FusionCategory ℂ C] (X : C) [Simple X] :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C ^ 2 / squaredNorm ℂ X) ∧
    IsIntegral ℤ (TensorCategory.globalDim ℂ C / (positiveNorm X : ℂ)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (TensorCategory.globalDim ℂ C / pivotalDimension ℂ p X) :=
  (intrinsic_iff.mpr
    (divisibility_of_standard (theorem11_of_remaining_geometry three sec inj) C)) X

open Lean in
run_cmd do
  for name in [``braid_comparison, ``braid_comparisons, ``periodic_rigid,
      ``configuration_integrality, ``periodic_local_bounds, ``theorem11_of_remaining_geometry,
      ``theorem11_intrinsic_of_remaining_geometry] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
