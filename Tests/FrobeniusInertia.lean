/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:18:40 +08:00
-/
import CatLib.FusionCategory.Frobenius.PowerRigidity
import CatLib.FusionCategory.Frobenius.InertiaWeights
import Lean.Util.CollectAxioms

/-! Regression tests for the punctured-sphere criterion for transfer of rigidity. -/

open CatLib.Frobenius.External.Companion Module LinearMap

variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [NormedField K] {κ : ℂ →+* K} {i : B →* A} {ρ : Representation ℂ A V}

example (N : NormalInclusion i) (c : PlaceContinuous κ ρ) (a : A)
    [FiniteDimensional ℂ (adicH1 κ (pull ρ i))]
    (h : N.firstRoots c a = 0) : ContinuousRigid κ (pull ρ i) := by
  rw [continuousRigid_iff]
  by_contra ne
  have : Nontrivial (adicH1 κ (pull ρ i)) := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨l,e⟩ := End.exists_eigenvalue ((N.coefficients ρ).h1 (κ := κ)
    (c.comp N.continuous) a)
  have hl : l ∈ N.firstRoots c a :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp e)
  rw [h] at hl
  exact Multiset.notMem_zero l hl

example {g h : A} (d : determinantFinite ρ) (e : IsConj g h)
    (bd : ∀ z ∈ (ρ g).charpoly.roots, ‖z‖ ≤ 1) : PureAt ρ h :=
  (PureAt.of_bound d bd).conj e

open Lean in
run_cmd do
  for name in [``free_cocycle, ``SpherePresentation.assign, ``SpherePresentation.ext,
      ``SpherePresentation.prefix_residue, ``SpherePresentation.invariant_of_annihilates,
      ``InvariantForm.has_primitive, ``InvariantForm.nondegenerate, ``InvariantForm.obstruction,
      ``NormalInclusion.reciprocal_eigenvalue, ``NormalInclusion.parabolic_weight,
      ``NormalInclusion.kills_of_weight, ``PowerKernel.vanish,
      ``FrobeniusMap.transfer, ``FrobeniusMap.below_of_rigid, ``FrobeniusMap.rigid_of_below,
      ``traceForm, ``adjoint_roots, ``PureAt.adjoint, ``FrobeniusMap.bound_descends,
      ``matrixPlace.inertia_power, ``regularTwist.weight_bound, ``PureAt.of_bound,
      ``FrobeniusMap.exclude_middle_of_pure, ``FrobeniusMap.rigidity_of_pure,
      ``FrobeniusMap.exclude_middle, ``FrobeniusMap.rigidity] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
