/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:31:15 +08:00
-/
import CatLib.FusionCategory.Frobenius.FiniteFieldReduction
import CatLib.FusionCategory.Frobenius.SimpleWeights
import CatLib.FusionCategory.Frobenius.FiniteConjugacy
import CatLib.FusionCategory.Frobenius.FiniteCurveGluing
import CatLib.FusionCategory.Frobenius.TangentCongruence
import Lean.Util.CollectAxioms

/-! Regression checks for descent and gluing of curve companions. -/

open CatLib.Frobenius.External.Companion Module

variable {A V : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {K : Type} [NormedField K] {ι : ℂ →+* K} {D : Set A} {ρ : Representation ℂ A V}

example [CompactSpace A] (h : PlaceContinuous ι ρ) (g : A) : UnitsAt ι ρ g := h.unitsAt g

example [CompactSpace A] (L : PointClasses A) (R : A → A → Prop)
    (h : ∀ x ∈ L.forward, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ z ∈ L.points n, ∀ y, IsConj z y → R x y) :
    CommonTests L.forward R := L.common h

example [CompactSpace A] (L : PointClasses A) (dense : Dense L.forward)
    (N : OpenNormalSubgroup A) {b : ℕ} (hb : 0 < b) {z : A} (hz : z ∈ L.points b) :
    ∃ (S : Finset ℕ) (w : ℕ → A), b ∈ S ∧ w b = z ∧
      (∀ n ∈ S, 0 < n ∧ w n ∈ L.points n) ∧
      ∀ {G : Type} [Group G] (f : G →* A),
        (∀ n ∈ S, ∃ g, IsConj (f g) (w n)) → FullMod N f :=
  L.force_quotient dense N hb hz

example (near : NearIdentity ι D ρ)
    (onto : ∃ C : Curve D, Function.Surjective C.map ∧ C.Lift ι ρ)
    (pairs : ∀ x ∈ D, ∀ y ∈ D, LiftedPair ι D ρ x y) : CurveData ι D ρ :=
  ⟨near,onto,CommonTests.of_pairs pairs⟩

example (h : CurveData ι D ρ) (pow : ∀ a ∈ D, ∀ n : ℕ, 0 < n → a^n ∈ D)
    (det : determinantFinite ρ) :
    ∃ τ : Representation ℂ A V, PlaceContinuous ι τ ∧ determinantFinite τ ∧
      ∀ a ∈ D, (ρ a).charpoly = (τ a).charpoly := by
  obtain ⟨τ,c,e⟩ := h.glue
  have m : ∀ a ∈ D, (ρ a).charpoly = (τ a).charpoly := by
    intro a ha
    apply charpoly_of_powers
    intro n
    cases n with
    | zero => rw [pow_zero,pow_zero]
    | succ k =>
      rw [← map_pow,← map_pow]
      exact (e _ (pow a ha _ (Nat.succ_pos k))).symm
  exact ⟨τ,c,finite_det_of_charpoly h.dense c det m,m⟩

example {G : Type} [Group G] [Group.FG G] {S : Set G} {r : ℕ} (hr : 0 < r)
    {π : Representation ℂ G V} (h : Admissible S r π)
    (F : CatLib.Frobenius.External.TraceField π)
    (fields : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∣ F.d →
      ∀ e : ℂ ≃+* PadicAlgCl ℓ, FiniteFieldInput V e S r) :
    ∀ g, IsIntegral ℤ (character π g) :=
  integral_of_finite_fields h hr F fields

open CatLib.Frobenius.Sphere in
example : PeriodicFiniteFields → ConfigurationIntegrality :=
  configuration_of_finite_fields

example {B : ProfiniteGrp} {T : Set B} {π : Representation ℂ B V}
    {ℓ : ℕ} [Fact ℓ.Prime] {e : ℂ ≃+* PadicAlgCl ℓ}
    (tower : FiberTower e.toRingHom T π)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (field : ∀ x ∈ T, character π x ∈ E) : NearIdentity e.toRingHom T π :=
  tower.near E field

example (X : FrobeniusPoints A) (cover : X.Exhaustive)
    (pure : ∀ x ∈ X.forward, AbsolutelyPureAt ρ x)
    (rankin : X.RankinTests (character ρ)) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ x ∈ X.forward, character ρ x ∈ E :=
  FrobeniusPoints.trace_field cover pure rankin.determined

example [CompactSpace A] [TotallyDisconnectedSpace A] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ℂ ≃+* PadicAlgCl ℓ} (d : FiniteCurveData e.toRingHom D ρ)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (field : ∀ x ∈ D, character ρ x ∈ E)
    (pow : ∀ x ∈ D, ∀ n : ℕ, 0 < n → x^n ∈ D) (det : determinantFinite ρ) :
    ∃ τ : Representation ℂ A V, PlaceContinuous e.toRingHom τ ∧ τ.IsIrreducible ∧
      determinantFinite τ ∧ ∀ x ∈ D, (ρ x).charpoly = (τ x).charpoly :=
  d.companion E field pow det

open Lean in
run_cmd do
  for name in [``invariant_basis, ``linear_semisimplification, ``trace_on_coset,
      ``boundedSequences.residue, ``uniform_coset_trace, ``Curve.factor,
      ``Curve.factor_of_generators, ``Curve.descend, ``CurveData.uniform, ``CurveData.glue,
      ``CommonTests.of_pairs, ``PointClasses.high, ``PointClasses.common,
      ``ArithmeticAction.curve_coefficients, ``adicMatrices.span, ``Curve.FunctionField.lift,
      ``PlaceBounded.unitsAt, ``PlaceContinuous.unitsAt, ``Curve.FunctionField.polynomials,
      ``EnoughCurves.unitsAt,
      ``nonzero_on_coset, ``ArithmeticAction.geometric_irreducible, ``adicMatrices.irreducible,
      ``one_coset, ``onto_of_classes, ``PointClasses.high_class, ``PointClasses.force_quotient,
      ``TraceRankBound.reconstruct, ``traceRankBound_of_quotients, ``irreducible_mod,
      ``CosetUniform.adic, ``FullMod.conj, ``FiniteCurveData.uniform, ``FiniteCurveData.glue,
      ``FiniteCurveData.companion, ``RigidTests.realized, ``RealizedTests.matches,
      ``irreducible_on_tests, ``OnCovers.admissible, ``RigidTests.matches, ``RigidInput.bound,
      ``CatLib.Frobenius.Sphere.configuration_of_rigid,
      ``SpectralTest.cancel, ``WeightExpansion.dimensions_of_limit, ``finite_adicH1,
      ``FrobeniusPoints.RigidityWeights.carries, ``FrobeniusPoints.Weights.rigidity,
      ``EnoughCurves.companion, ``EnoughCurves.pure,
      ``trace_samples, ``trace_quotients, ``uniform_fiber_traces,
      ``NearIdentity.of_trace_field, ``UnitsAt.inv, ``UnitsAt.pow, ``UnitsAt.procyclic,
      ``Controlled.exists_of_field, ``Controlled.of_lift, ``NearIdentity.of_tangent,
      ``FiberTower.near_of_bounded, ``NearIdentity.of_open, ``FiberTower.of_procyclic, ``FiberTower.near, ``FiberTests.of_towers,
      ``EnoughCurves.absolute, ``AbsolutelyPureAt.algebraic, ``FrobeniusPoints.trace_field,
      ``PolarSum.detects, ``RankinComparison.fixed, ``FrobeniusPoints.RankinTests.determined,
      ``FiberTests.of_estimates,
      ``FrobeniusPoints.Weights.formula, ``FiberTests.transfer,
      ``FiniteFieldInput.specialization, ``integral_of_finite_fields,
      ``CatLib.Frobenius.Sphere.configuration_of_finite_fields] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
