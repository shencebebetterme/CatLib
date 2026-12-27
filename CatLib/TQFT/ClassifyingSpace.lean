/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.TQFT.BundleMass
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-! # Finite gauge theory from a classifying space

The mapping space into a K(G,1) models the principal G-bundles on a compact manifold.
We identify components naturally under pullback, compare homotopy weight with the
reciprocal automorphism order, and compute the mass without assuming a CW model.
-/

open CatLib CatLib.FiniteGauge CategoryTheory Topology

namespace Topology

universe u v w

/-- The topological space `X` is an Eilenberg–MacLane space of type `K(G, 1)` for the group `G`:
it is path-connected, and at every base point `x` its fundamental group is isomorphic to `G`
and its homotopy groups `π_n(X, x)` are trivial for all `n ≥ 2`.

See more: afw-3-manifold-groups p.32
Convention: the space is path-connected, which the source's standing conventions assume, and the conditions on the homotopy groups are imposed at every base point. -/
def IsEilenbergMacLaneOne (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ x : X, Nonempty (FundamentalGroup X x ≃* G) ∧ ∀ n ≥ 2, Subsingleton (π_ n X x)

/-- A classifying space of a finite group has finite homotopy in degrees zero and one. -/
theorem IsEilenbergMacLaneOne.isPiFiniteOfLevel {G : Type*} [Group G] [Finite G]
    {X : Type*} [TopologicalSpace X] (hX : IsEilenbergMacLaneOne G X) :
    IsPiFiniteOfLevel 1 X := by
  have := hX.1
  refine ⟨fun i x hi => (hX.2 x).2 i hi, inferInstance, fun i x hi => ?_⟩
  obtain rfl | hi : i = 1 ∨ 2 ≤ i := by omega
  · obtain ⟨θ⟩ := (hX.2 x).1
    exact Finite.of_equiv G (HomotopyGroup.pi1EquivFundamentalGroup.trans θ.toEquiv).symm
  · have := (hX.2 x).2 i hi
    exact Finite.of_subsingleton

/-- On a compact manifold, the mapping space is a finite 1-groupoid whose homotopy
cardinality is the sum of reciprocal automorphism orders over principal bundles.
For a connected source this is also the normalized number of representations.
The bundle classification is natural in the source. The corresponding identification
of state spaces works over every field. With basepoints fixed, a map determines the
conjugacy class of its induced homomorphism and has weight the reciprocal of the
order of the image centralizer.

See Freed–Quinn (1.1), (2.6), (2.7), (5.13) and (5.14). -/
theorem classifyingSpace_isUntwistedDijkgraafWitten (G : Type w) [Group G] [Finite G]
    (X : Type v) [TopologicalSpace X] (hX : IsEilenbergMacLaneOne G X) (k : Type*) [Field k] :
    (∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      IsPiFiniteOfLevel 1 C(M, X) ∧
        (∀ f : C(M, X), Finite (FundamentalGroup C(M, X) f)) ∧
        homotopyCardinality C(M, X) = partitionFunction G M ∧
        ∀ [ConnectedSpace M] (m : M), Finite (FundamentalGroup M m →* G) ∧
          homotopyCardinality C(M, X) =
            (Nat.card (FundamentalGroup M m →* G) : ℚ) / Nat.card G) ∧
    (∃ Φ : ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ZerothHomotopy C(S, X) ≃ Quotient (isIsomorphicSetoid (PrincipalBundle G S)),
      (∀ (d e : ℕ) (S T : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
          [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [TopologicalSpace T] [T2Space T]
          [CompactSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin e)) T] (g : C(S, T))
          (f : C(T, X)) (P : PrincipalBundle G T),
        Φ e T (ZerothHomotopy.mk f) = Quotient.mk _ P →
          Φ d S (ZerothHomotopy.mk (f.comp g)) = Quotient.mk _ (P.pullback g)) ∧
      ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
          [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ∃ L : (ZerothHomotopy C(S, X) → k) ≃ₗ[k]
            (Quotient (isIsomorphicSetoid (PrincipalBundle G S)) → k),
          ∀ F c, L F (Φ d S c) = F c) ∧
    ∀ (b : X) (θ : FundamentalGroup X b ≃* G) (d : ℕ) (S : Type u) [TopologicalSpace S]
        [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
        [ConnectedSpace S] (s : S),
      ∃ Ψ : ZerothHomotopy C(S, X) ≃ @MulAction.orbitRel.Quotient G (FundamentalGroup S s →* G) _
          (MonoidHom.conjMulAction (FundamentalGroup S s) G),
        ∀ (f : C(S, X)) (p : Path (f s) b) (γ : FundamentalGroup S s →* G),
          γ = θ.toMonoidHom.comp
              ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
                (FundamentalGroup.map f s)) →
            Ψ (ZerothHomotopy.mk f) = (Quotient.mk'' γ :
              @MulAction.orbitRel.Quotient G (FundamentalGroup S s →* G) _
                (MonoidHom.conjMulAction (FundamentalGroup S s) G)) ∧
              homotopyWeight C(S, X) f = 1 / Nat.card (Subgroup.centralizer (Set.range γ)) := by
  have hfinite := hX.isPiFiniteOfLevel
  obtain ⟨hXc, hXπ⟩ := hX
  have hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x) :=
    fun x k hk => (hXπ x).2 k hk
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨θ₀⟩ := (hXπ x₀).1
  obtain ⟨U, -, hsurj, hinj⟩ := HomotopyFinite.exists_transport_of_mulEquiv x₀ θ₀
  refine ⟨fun n M _ _ _ _ => ?_, ?_, fun b θ d S _ _ _ _ _ s => ?_⟩
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
    have hM := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin n)) M
    obtain ⟨N, K, hK, e, r, hre⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean M n
    have hfin := HomotopyFinite.isPiFiniteOfLevel_of_retract hK e r hre hfinite
    have heq := HomotopyFinite.homotopyCardinality_eq_partitionFunction hsurj hinj hπ hK e r hre hM
    refine ⟨hfin, fun f => ?_, heq, fun m => ?_⟩
    · have := hfin.finite_homotopyGroup 1 f Nat.one_pos
      exact Finite.of_equiv _ HomotopyGroup.pi1EquivFundamentalGroup
    · have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
      exact ⟨ChartedSpace.finite_monoidHom_fundamentalGroup (EuclideanSpace ℝ (Fin n)) M m G,
        heq.trans (partitionFunction_eq_card_div_card hM m)⟩
  · have key : ∀ (d : ℕ) (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S]
        [ChartedSpace (EuclideanSpace ℝ (Fin d)) S],
        ∃ Φ : ZerothHomotopy C(S, X) ≃ Quotient (isIsomorphicSetoid (PrincipalBundle G S)),
          ∀ (f : C(S, X)) (P : PrincipalBundle G S) (σ : ∀ x, P.proj ⁻¹' {x}),
            Φ (ZerothHomotopy.mk f) = Quotient.mk _ P ↔
              IsIsomorphic (HomotopyFinite.pullTransport U f)
                (P.toPathTransport σ) := by
      intro d S _ _ _ _
      have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) S
      obtain ⟨N, K, hK, e, r, hre⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean S d
      exact HomotopyFinite.exists_zerothHomotopy_equiv_isoClass hsurj hinj hπ hK e r hre
        (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin d)) S)
    choose Φ hΦ using key
    refine ⟨Φ, fun d e S T _ _ _ _ _ _ _ _ g f P h => ?_, fun d S _ _ _ _ =>
      ⟨LinearEquiv.funCongrLeft k k (Φ d S).symm,
        fun F c => congrArg F ((Φ d S).symm_apply_apply c)⟩⟩
    let σ : ∀ x, P.proj ⁻¹' {x} := fun x =>
      ⟨(P.isQuotientCoveringMap.surjective x).choose,
        (P.isQuotientCoveringMap.surjective x).choose_spec⟩
    exact (hΦ d S (f.comp g) (P.pullback g) (P.pullbackPoints g σ)).2
      (HomotopyFinite.pullback_class_eq f g P σ ((hΦ e T f P σ).1 h))
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨N, K, hK, e, r, hre⟩ := HomotopyFinite.exists_retract_gridComplex_euclidean S d
    obtain ⟨V, hV, hsurj', hinj'⟩ := HomotopyFinite.exists_transport_of_mulEquiv b θ
    obtain ⟨Φ, hΦ⟩ := HomotopyFinite.exists_zerothHomotopy_equiv_conjClass hsurj' hinj' hπ hK e r
      hre θ hV s
    refine ⟨Φ, fun f p γ hγ => ?_⟩
    subst hγ
    exact ⟨hΦ f p, HomotopyFinite.homotopyWeight_eq_one_div hsurj' hinj' hπ hK e r hre θ hV s f p⟩

end Topology
