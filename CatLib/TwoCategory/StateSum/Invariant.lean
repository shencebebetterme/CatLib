/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:34:06 +08:00
-/
module

public import CatLib.QuantumTopology.ComponentDimension
public import CatLib.QuantumTopology.Surface
public import CatLib.TwoCategory.StateSum.Pachner.Invariant
public import CatLib.TwoCategory.StateSum.SingularManifold
import CatLib.TwoCategory.StateSum.SingularManifold.Theorems

/-! # The Douglas–Reutter invariant of oriented singular four-manifolds

The input is CatLib's cubical Gray tensor and its prefusion proof, together
with a spherical pivotal structure in the semistrict conventions. The value
uses the full 10j action and dual tetrahedron bases. Both moves and oriented
PL homeomorphisms compare *arbitrary* skeletons of simple labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory TensorActions TriangulationB
open DouglasReutter (IsStateSum)
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] CategoryStruct.toQuiver Bicategory.toCategoryStruct

variable {B : Type*} [Bicategory B] [Strict B] [∀ X Y : B, Abelian (X ⟶ Y)]
    {G : MonoidStructure B}

/-- A single skeleton suffices for every triangulation. -/
theorem MonoidStructure.hasSkeleton (G : MonoidStructure B) :
    Nonempty (DouglasReutter.Skeleton G.actions) :=
  DouglasReutter.nonempty_skeleton_semistrictMonoidal G.actions

namespace IsPrefusion
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [∀ X Y : B, Linear k (X ⟶ Y)]
    (h : Gray.IsPrefusion k G) {P : G.actions.PlanarPivotal}
    (S : Pivotal P) (hS : S.IsSpherical)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : TriangulationB X} {U : TriangulationB Y}
    (hT : T.complex.IsSingularCombinatorialManifold 4)
    (hU : U.complex.IsSingularCombinatorialManifold 4)
    (o : T.Orientation 4) (o' : U.Orientation 4)

include h in
/-- The vertex normalization is exactly the intrinsic CatLib dimension. -/
theorem stateSum_dimension_eq :
    letI := h.finite
    Bicategory.dim B k = dimension k B := by
  let := h.finite
  exact FinitePresemisimple.dimension_eq k B

include h in
theorem stateSum_dimension_ne_zero : Bicategory.dim B k ≠ 0 := by
  let := h.finite
  exact h.stateSum_dimension_eq ▸ h.dimension_ne_zero

include hT o in
theorem tetrahedra_bound (t : T.Simplex 3) :
    Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2 :=
  DouglasReutter.Locality.card_simplex_le_two hT o t

/-- Evaluation with a prescribed set of simple representatives. -/
def stateSumWith (Ω : DouglasReutter.Skeleton G.actions) : k :=
  DouglasReutter.stateSum h.tensorActions S hS (tetrahedra_bound hT o) Ω o

/-- Characterise the computed scalar, eliminating the existential side conditions. -/
theorem isStateSum_iff (Ω : DouglasReutter.Skeleton G.actions) (z : k) :
    IsStateSum h.tensorActions S Ω o z ↔ z = h.stateSumWith S hS hT o Ω := by
  constructor
  · rintro ⟨_, _, e⟩
    exact e
  · exact fun e => ⟨hS, tetrahedra_bound hT o, e⟩

/-- The three bistellar moves and changes of vertex order preserve the scalar. -/
theorem stateSumWith_bistellar (e : IsOrientedBistellarEquivalent o o')
    (Ω Ω' : DouglasReutter.Skeleton G.actions) :
    h.stateSumWith S hS hT o Ω = h.stateSumWith S hS hU o' Ω' := by
  obtain ⟨z, a, b⟩ :=
    (DouglasReutter.exists_isStateSum_of_isOrientedBistellarEquivalent_proved
      S h.tensorActions hS).2 T U hT hU o o' e Ω Ω'
  exact ((h.isStateSum_iff S hS hT o Ω z).mp a).symm.trans
    ((h.isStateSum_iff S hS hU o' Ω' z).mp b)

/-- The representatives may vary even on a fixed triangulation. -/
theorem stateSumWith_independent (Ω Ω' : DouglasReutter.Skeleton G.actions) :
    h.stateSumWith S hS hT o Ω = h.stateSumWith S hS hT o Ω' :=
  h.stateSumWith_bistellar S hS hT hT o o .refl Ω Ω'

/-- Independence of the triangulation and the choice of simple representatives. -/
theorem stateSumWith_pl (e : IsOrientedPLHomeomorphic o o')
    (Ω Ω' : DouglasReutter.Skeleton G.actions) :
    h.stateSumWith S hS hT o Ω = h.stateSumWith S hS hU o' Ω' := by
  obtain ⟨z, a, b⟩ :=
    (DouglasReutter.exists_isStateSum_of_isOrientedPLHomeomorphic_proved
      S h.tensorActions hS).2.2 T U hT hU o o' e Ω Ω'
  exact ((h.isStateSum_iff S hS hT o Ω z).mp a).symm.trans
    ((h.isStateSum_iff S hS hU o' Ω' z).mp b)

/-- The four-manifold invariant, with no choice of labels in its arguments. -/
def stateSum : k := h.stateSumWith S hS hT o G.hasSkeleton.some

theorem stateSum_eq (Ω : DouglasReutter.Skeleton G.actions) :
    h.stateSum S hS hT o = h.stateSumWith S hS hT o Ω :=
  h.stateSumWith_independent S hS hT o _ _

theorem stateSum_pl (e : IsOrientedPLHomeomorphic o o') :
    h.stateSum S hS hT o = h.stateSum S hS hU o' :=
  h.stateSumWith_pl S hS hT hU o o' e _ _

include hS hT in
/-- One and only one number satisfies the state sum condition for every skeleton. -/
theorem existsUnique_stateSum :
    ∃! z : k, ∀ Ω, IsStateSum h.tensorActions S Ω o z := by
  refine ⟨h.stateSum S hS hT o, fun Ω => (h.isStateSum_iff S hS hT o Ω _).mpr
    (h.stateSum_eq S hS hT o Ω), fun z hz => ?_⟩
  exact (h.isStateSum_iff S hS hT o G.hasSkeleton.some z).mp (hz _)

omit [IsAlgClosed k] [CharZero k] in
include h in
theorem finite_states (Ω : DouglasReutter.Skeleton G.actions) :
    Finite {Γ : DouglasReutter.State G.actions T.complex.toPreAbstractSimplicialComplex //
      Γ.IsIn Ω} :=
  DouglasReutter.finite_isIn h.tensorActions Ω

/-- Any basis in each positive associator space and any dual family in the
negative space evaluate the same invariant, for any choice of labels. -/
theorem stateSum_dual_basis (Ω : DouglasReutter.Skeleton G.actions)
    (e : ∀ (Γ : DouglasReutter.State G.actions T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Module.Basis (Fin (Module.finrank k (Γ.AssocSpace true κ))) k (Γ.AssocSpace true κ))
    (d : ∀ (Γ : DouglasReutter.State G.actions T.complex.toPreAbstractSimplicialComplex)
      (κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
      Fin (Module.finrank k (Γ.AssocSpace true κ)) → Γ.AssocSpace false κ)
    (hd : ∀ (Γ : DouglasReutter.State G.actions T.complex.toPreAbstractSimplicialComplex)
      κ i j, Γ.pairing h.tensorActions S κ (d Γ κ i) (e Γ κ j) = if i = j then 1 else 0) :
    DouglasReutter.stateSumWith h.tensorActions S Ω o e d = h.stateSum S hS hT o := by
  rw [h.stateSum_eq S hS hT o Ω]
  exact DouglasReutter.stateSumWith_eq_stateSum h.tensorActions S hS
    (tetrahedra_bound hT o) Ω o e d hd

open StateSum.Surface in
/-- The open mate and ribbon conditions can replace the spherical trace test. -/
theorem stateSum_pl_of_mates (m : (ofStrict S).MateCoherence) (r : (ofStrict S).Ribbon)
    (e : IsOrientedPLHomeomorphic o o') :
    h.stateSum S (isSpherical_of_mates S h m r) hT o =
      h.stateSum S (isSpherical_of_mates S h m r) hU o' :=
  h.stateSum_pl S _ hT hU o o' e

end IsPrefusion
end CatLib.TwoCategory.Gray
