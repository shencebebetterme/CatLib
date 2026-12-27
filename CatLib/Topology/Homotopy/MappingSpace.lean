/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1163–1164.
-/
module

public import CatLib.Topology.Homotopy.NeighbourhoodExtension
public import CatLib.Topology.Homotopy.RetractFinite
public import CatLib.Topology.Homotopy.Weight
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # Mapping spaces with π-finite target

A retract of a finite cubical complex preserves the truncation bound of the target
under mapping spaces. This applies in particular to compact Hausdorff manifolds,
with or without boundary. No CW hypothesis on the target is needed.
-/

open CatLib.HomotopyFinite
open scoped ContinuousMap Topology

namespace Topology

universe u v

/-- For a locally compact domain the homotopy classes of maps are the path components of the
mapping space. -/
theorem zerothHomotopy_mk_eq_of_homotopic {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S]
    {X : Type v} [TopologicalSpace X] {f g : C(S, X)} :
    (Quotient.mk (pathSetoid C(S, X)) f = Quotient.mk (pathSetoid C(S, X)) g) ↔ f.Homotopic g := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨γ⟩
    exact ⟨⟨γ.toContinuousMap.uncurry, fun x => DFunLike.congr_fun γ.source x,
      fun x => DFunLike.congr_fun γ.target x⟩⟩
  · rintro ⟨H⟩
    exact ⟨⟨H.toContinuousMap.curry, ContinuousMap.ext H.apply_zero,
      ContinuousMap.ext H.apply_one⟩⟩

/-- For locally compact domains a path of maps and a homotopy give interchangeable
equivalence relations, also across universes. -/
def mappingComponentsEquiv (M : Type*) [TopologicalSpace M] [LocallyCompactSpace M]
    (X : Type*) [TopologicalSpace X] :
    ZerothHomotopy C(M, X) ≃ Quot (ContinuousMap.Homotopic : C(M, X) → C(M, X) → Prop) where
  toFun := Quotient.lift (Quot.mk _) fun _ _ h =>
    Quot.sound (zerothHomotopy_mk_eq_of_homotopic.mp (Quotient.sound h))
  invFun := Quot.lift (Quotient.mk _) fun _ _ h => zerothHomotopy_mk_eq_of_homotopic.mpr h
  left_inv c := Quotient.inductionOn c fun _ => rfl
  right_inv c := Quot.inductionOn c fun _ => rfl

variable {X : Type*} [TopologicalSpace X] (M : Type*) [TopologicalSpace M] [CompactSpace M]
  [T2Space M]

/-- The truncation bound is unchanged for a compact charted domain with a model
admitting extensions and a finite coordinate embedding. -/
theorem IsPiFiniteOfLevel.continuousMap_charted {n : ℕ} (h : IsPiFiniteOfLevel n X)
    {H : Type*} [TopologicalSpace H] [Nonempty H] [TietzeExtension.{0} H] [ChartedSpace H M]
    {d : ℕ} (j : C(H, Fin d → ℝ)) (hj : Function.Injective j) :
    IsPiFiniteOfLevel n C(M, X) := by
  obtain ⟨_, _, hK, e, r, hre⟩ := exists_retract_gridComplex M j hj
  exact isPiFiniteOfLevel_of_retract hK e r hre h

/-- Mapping spaces from a compact manifold with boundary into a π-finite space are π-finite. -/
theorem IsPiFinite.continuousMap_halfSpace (h : IsPiFinite X) (n : ℕ) [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M] : IsPiFinite C(M, X) := by
  obtain ⟨_, _, hK, e, r, hre⟩ := exists_retract_gridComplex_halfSpace M n
  obtain ⟨d, hd⟩ := h
  exact ⟨d, isPiFiniteOfLevel_of_retract hK e r hre hd⟩

/-- Mapping spaces from a closed manifold into a π-finite space are π-finite. -/
theorem IsPiFinite.continuousMap (h : IsPiFinite X) (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : IsPiFinite C(M, X) := by
  obtain ⟨_, _, hK, e, r, hre⟩ := exists_retract_gridComplex_euclidean M n
  obtain ⟨d, hd⟩ := h
  exact ⟨d, isPiFiniteOfLevel_of_retract hK e r hre hd⟩

/-- The state space of functions on mapping components is finite dimensional over any
field. Its dimension counts homotopy classes of maps. -/
theorem IsPiFinite.mappingStates (h : IsPiFinite X) (n : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (k : Type*) [Field k] :
    Finite (ZerothHomotopy C(M, X)) ∧
      Finite (Quot (ContinuousMap.Homotopic : C(M, X) → C(M, X) → Prop)) ∧
      FiniteDimensional k (ZerothHomotopy C(M, X) → k) ∧
      Module.finrank k (ZerothHomotopy C(M, X) → k) = Nat.card (ZerothHomotopy C(M, X)) := by
  obtain ⟨_, hd⟩ := h.continuousMap M n
  have hfin := hd.finite_zerothHomotopy
  refine ⟨hfin, (mappingComponentsEquiv M X).finite_iff.mp hfin, inferInstance, ?_⟩
  have := Fintype.ofFinite (ZerothHomotopy C(M, X))
  rw [Module.finrank_pi, Nat.card_eq_fintype_card]

end Topology
