/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:42:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberMaps
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Frobenius on the first cohomology of a fibration

The first cohomology has two contributions. One comes from the
cohomology of the base with coefficients in the fiber invariants.
The other consists of the invariant classes on the fiber. Both
contributions use the arithmetic action of the base.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}

namespace FiberSequence

variable (S : FiberSequence j k i q p)
variable [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
variable [T2Space B] [IsTopologicalGroup B]

local notation "β" => pull ρ (j.comp i)
local notation "α₀" => pull ρ j
local notation "L" => S.directZero ρ

variable [FiniteDimensional ℂ V]

theorem finite_total (c : PlaceContinuous κ ρ)
    [FiniteDimensional ℂ (adicCocycles κ β)]
    [FiniteDimensional ℂ (adicH1 κ (pull L k))] (proj : InvariantProjections α₀) : FiniteDimensional ℂ (adicH1 κ α₀) := by
  have : FiniteDimensional ℂ (adicH1 κ β) :=
    Module.Finite.of_surjective (mkClass κ β) adicCocycles.onto
  exact Module.Finite.of_exact (f := (S.inflate ρ).first κ) (g := S.restrictOne c)
    (S.exact c) (S.onto_restrictOne c proj)

theorem split_character (c : PlaceContinuous κ ρ)
    [FiniteDimensional ℂ (adicCocycles κ β)]
    [FiniteDimensional ℂ (adicH1 κ (pull L k))] (proj : InvariantProjections α₀)
    [CompactSpace B] [CompactSpace Q] [T2Space U] [IsTopologicalGroup U]
    [FiniteDimensional ℂ (adicH1 κ β)] [FiniteDimensional ℂ (adicH1 κ α₀)]
    (d : PlaceContinuous κ (pull L k)) (a : A) :
    character ((S.total.coefficients ρ).h1 (S.total_cont c)) a =
    character ((S.base.coefficients L).h1 d) (p a) +
    character (S.base.coefficients (S.directOne c)).h0 (p a) :=
  trace_exact ((S.inflate ρ).first κ) (S.restrictOne c)
    (S.geom.fromQuotient_injective (S.pull_zero ρ))
    (S.onto_restrictOne c proj) (S.exact c)
    (S.equivariant_inflate c d a) (S.equivariant_restriction c a)

theorem split_roots (c : PlaceContinuous κ ρ)
    [FiniteDimensional ℂ (adicCocycles κ β)]
    [FiniteDimensional ℂ (adicH1 κ (pull L k))] (proj : InvariantProjections α₀)
    [CompactSpace B] [CompactSpace Q] [T2Space U] [IsTopologicalGroup U]
    [FiniteDimensional ℂ (adicH1 κ β)] [FiniteDimensional ℂ (adicH1 κ α₀)]
    (d : PlaceContinuous κ (pull L k)) (a : A) :
    ((S.total.coefficients ρ).h1 (S.total_cont c) a).charpoly.roots =
    ((S.base.coefficients L).h1 d (p a)).charpoly.roots +
      ((S.base.coefficients (S.directOne c)).h0 (p a)).charpoly.roots :=
  roots_of_character_sum (ρ := (S.total.coefficients ρ).h1 (S.total_cont c))
    (τ := pull ((S.base.coefficients L).h1 d) p)
    (σ := pull (S.base.coefficients (S.directOne c)).h0 p)
    (S.split_character c proj d) a

end FiberSequence

end CatLib.Frobenius.External.Companion
