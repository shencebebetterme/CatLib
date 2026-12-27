/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R580.
-/
module

public import CatLib.Topology.Covering.ColouringExistence
public import CatLib.TQFT.FiniteGauge
public import CatLib.Topology.Triangulation.Cocycle
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

/-! # Dijkgraaf–Witten theory on a triangulated space

The pulled-back associator cocycle defines a simplicial cohomology class on the
triangulation. Its evaluation on the signed fundamental cycle gives the bundle action.
Counting vertex framings identifies the state sum with the weighted bundle sum.
The base may be disconnected, and the proof needs no manifold hypotheses.
-/

open CategoryTheory
universe u v

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The **Dijkgraaf–Witten state sum** of the triangulation `T` with `v` ordered vertices,
oriented by `o`, for a function `ω` of three elements of the group `G` with values in the circle
group:
`Z = |G| ^ (-v) * ∑_g ∏_Δ ω (g₀₁, g₁₂, g₂₃) ^ ε(Δ)`,
where `g` runs over the flat `G`-colourings of `T`, `Δ` runs over the tetrahedra of `T`, the
colours `g₀₁, g₁₂, g₂₃` are those of the edges joining consecutive vertices of `Δ` in increasing
order, and `ε(Δ) = ±1` is the sign of `Δ` for the orientation.  The value is a complex number.
The order of the vertices is that of their numbering `0, …, v - 1` in `T`.  For an infinite group
`G` the factor `|G| ^ (-v)` is read as `0 ^ v`, so the value is `0` as soon as the triangulation
has a vertex.

See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology (1990), Section 6
Convention: normalised by `|G| ^ (-v)` for `v` vertices; a tetrahedron with vertices `0 < 1 < 2 < 3` has weight `ω (g₀₁, g₁₂, g₂₃)` if its sign is `1`, the inverse if `-1`; defined for every function `ω`, a cocycle in the source, and for infinite groups, outside the source, with `1 / |G|` read as `0`. -/
noncomputable def dijkgraafWitten (T : TriangulationB X) (o : T.Orientation 3) {G : Type*}
    [Group G] (ω : G → G → G → Circle) : ℂ :=
  ((Nat.card G : ℂ)⁻¹) ^ T.numVertices *
    ∑ᶠ g : T.FlatColouring G, ((g.phase o ω : Circle) : ℂ)

end TriangulationB

namespace CatLib.FiniteGauge

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Over a triangulated space there are finitely many isomorphism classes of principal bundles
with a given finite group. -/
theorem finite_isoClass_of_triangulation [Finite Γ] (T : TriangulationB X) :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundle Γ X))) :=
  finite_isoClass_of_framed (fun i => T.toHomeomorph (T.complex.vertex i))
    (fun P t => P.colouring T t) (PrincipalBundle.exists_colouring_eq T)
    fun P Q t t' h => P.exists_hom_of_colouring_eq T Q t t' h

/-- A principal bundle with finite group over a triangulated space has finitely many
automorphisms. -/
theorem PrincipalBundle.finite_aut_of_triangulation [Finite Γ] (T : TriangulationB X)
    (P : PrincipalBundle Γ X) : Finite (Aut P) :=
  P.finite_aut_of_joined (fun i => T.toHomeomorph (T.complex.vertex i)) T.exists_joined_vertex

namespace PrincipalBundle

variable {A : Type*} [CommGroup A] (T : TriangulationB X) {ω η : Γ → Γ → Γ → A}

/-- Characteristic class obtained by pulling the group cocycle back along edge holonomies. -/
noncomputable def charClass (P : PrincipalBundle Γ X) (hω : IsAssociatorCocycle ω) :
    T.ThirdCohomology A :=
  (P.colouring T (fun _ => (P.nonempty_fiber _).some)).pullback hω

/-- Any choice of frames computes the same characteristic class. -/
theorem charClass_eq (P : PrincipalBundle Γ X) (hω : IsAssociatorCocycle ω)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    P.charClass T hω = (P.colouring T t).pullback hω := by
  obtain ⟨_, h⟩ := P.colouring_gauge T t (fun _ => (P.nonempty_fiber _).some)
  exact TriangulationB.FlatColouring.IsGauge.pullback_eq hω h

theorem charClass_eq_of_cohomologous (P : PrincipalBundle Γ X) (hω : IsAssociatorCocycle ω)
    (hη : IsAssociatorCocycle η) (h : AssociatorCohomologous ω η) :
    P.charClass T hω = P.charClass T hη :=
  TriangulationB.FlatColouring.pullback_eq_of_cohomologous hω hη h _

theorem charClass_eq_of_hom {P Q : PrincipalBundle Γ X} (f : P ⟶ Q)
    (hω : IsAssociatorCocycle ω) : P.charClass T hω = Q.charClass T hω := by
  let t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)} :=
    fun _ => (P.nonempty_fiber _).some
  let t' : ∀ i, Q.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)} :=
    fun i => ⟨f.toFun (t i), (f.proj_toFun _).trans (t i).property⟩
  rw [P.charClass_eq T hω t, Q.charClass_eq T hω t', colouring_eq_of_hom T f t t' (fun _ => rfl)]

variable {T} in
/-- Exponentiated action on the fundamental cycle. -/
noncomputable def action (P : PrincipalBundle Γ X) (o : T.Orientation 3)
    (hω : IsAssociatorCocycle ω) : A :=
  o.evaluate (P.charClass T hω)

end PrincipalBundle

variable {T : TriangulationB X} {ω : Γ → Γ → Γ → Circle}

/-- The twisted partition function, summed over isomorphism classes of principal bundles. -/
noncomputable def twistedPartitionFunction (o : T.Orientation 3) (hω : IsAssociatorCocycle ω) : ℂ :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundle Γ X)),
    Quotient.lift (fun P : PrincipalBundle Γ X => ((P.action o hω : Circle) : ℂ) / (Nat.card (Aut P) : ℂ))
      (fun P Q (h : IsIsomorphic P Q) => h.elim fun e => by
        rw [PrincipalBundle.action, PrincipalBundle.action,
          PrincipalBundle.charClass_eq_of_hom T e.hom hω, Nat.card_congr e.conjAut.toEquiv]) c

/-- Dijkgraaf–Witten (1990), §6. Flat colourings count framed bundles. Forgetting
the framing gives each bundle its reciprocal automorphism weight. -/
theorem dijkgraafWitten_eq_twistedPartitionFunction [Finite Γ]
    (o : T.Orientation 3) (hω : IsAssociatorCocycle ω) :
    T.dijkgraafWitten o ω = twistedPartitionFunction o hω := by
  unfold twistedPartitionFunction
  rw [finsum_isoClass_eq_finsum_framed_div (fun i => T.toHomeomorph (T.complex.vertex i))
    T.exists_joined_vertex ℂ (fun P t => P.colouring T t)
    (fun f t t' h => PrincipalBundle.colouring_eq_of_hom T f t t' h)
    (PrincipalBundle.exists_colouring_eq T)
    (fun P Q t t' h => P.exists_hom_of_colouring_eq T Q t t' h) _
    (fun g : T.FlatColouring Γ => ((g.phase o ω : Circle) : ℂ)) (fun P t => by
      change ((P.action o hω : Circle) : ℂ) / _ = _
      rw [PrincipalBundle.action, P.charClass_eq T hω t]
      rfl)]
  rw [TriangulationB.dijkgraafWitten, Nat.card_fin, inv_pow, div_eq_inv_mul]

theorem PrincipalBundle.action_eq_of_isIsomorphic {P Q : PrincipalBundle Γ X}
    (h : IsIsomorphic P Q) (o : T.Orientation 3) (hω : IsAssociatorCocycle ω) :
    P.action o hω = Q.action o hω :=
  h.elim fun e => congrArg o.evaluate (PrincipalBundle.charClass_eq_of_hom T e.hom hω)

/-- Gauge-equivalent associators have equal Dijkgraaf–Witten state sums. -/
theorem dijkgraafWitten_eq_of_cohomologous {η : Γ → Γ → Γ → Circle} (o : T.Orientation 3)
    (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)
    (h : AssociatorCohomologous ω η) : T.dijkgraafWitten o ω = T.dijkgraafWitten o η := by
  unfold TriangulationB.dijkgraafWitten
  congr 1
  apply congrArg finsum
  funext g
  rw [← TriangulationB.FlatColouring.evaluate_pullback hω,
    TriangulationB.FlatColouring.pullback_eq_of_cohomologous hω hη h,
    TriangulationB.FlatColouring.evaluate_pullback]

/-- The unit cocycle recovers the untwisted groupoid cardinality, also on a disconnected base. -/
theorem dijkgraafWitten_one [Finite Γ] (o : T.Orientation 3) :
    T.dijkgraafWitten o (fun _ _ _ : Γ => (1 : Circle)) = (partitionFunction Γ X : ℂ) := by
  have hc : IsAssociatorCocycle (fun _ _ _ : Γ => (1 : Circle)) := by
    intro a b c d
    simp
  have := finite_isoClass_of_triangulation (Γ := Γ) T
  let _ := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundle Γ X)))
  rw [dijkgraafWitten_eq_twistedPartitionFunction o hc, twistedPartitionFunction,
    partitionFunction, groupoidCardinality, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Rat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h P =>
    change ((P.action o hc : Circle) : ℂ) / (Nat.card (Aut P) : ℂ) =
      ((1 / (Nat.card (Aut P) : ℚ) : ℚ) : ℂ)
    rw [PrincipalBundle.action, PrincipalBundle.charClass,
      TriangulationB.FlatColouring.evaluate_pullback]
    simp [TriangulationB.FlatColouring.phase, TriangulationB.FlatColouring.tetrahedron]

end CatLib.FiniteGauge
