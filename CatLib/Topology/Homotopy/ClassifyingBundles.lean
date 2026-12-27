/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Homotopy.ClassifyingMaps
public import CatLib.Topology.Covering.PrincipalTransport

@[expose] public section

/-!
# Components of maps into an aspherical space as bundles and as homomorphisms

The bijection of path components of a space of maps with gauge classes becomes, on locally
path-connected and semilocally simply connected sources, a bijection with the isomorphism classes
of principal bundles which is natural in the source
(`HomotopyFinite.exists_zerothHomotopy_equiv_isoClass`, `HomotopyFinite.pullback_class_eq`).  On a
path connected source with base point it is a bijection with the conjugacy classes of the
homomorphisms of the fundamental group which sends a map to the homomorphism that it induces
(`HomotopyFinite.exists_zerothHomotopy_equiv_conjClass`), and the weight of a map is the reciprocal
of the centraliser of the induced homomorphism (`HomotopyFinite.homotopyWeight_eq_one_div`).
-/

open CategoryTheory Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

universe u v w z

namespace CatLib.HomotopyFinite

variable {X : Type v} [TopologicalSpace X] {G : Type w} [Group G]

/-- The holonomies at the two ends of a path correspond under the isomorphism of the fundamental
groups given by the path, up to conjugation by the transport of the path. -/
theorem holonomyHom_mulEquivOfPath (U : PathTransport X G) {x₀ x₁ : X} (p : Path x₀ x₁)
    (c : FundamentalGroup X x₀) :
    U.holonomyHom x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath p c) =
      (U.along p)⁻¹ * U.holonomyHom x₀ c * U.along p := by
  obtain ⟨ℓ, rfl⟩ := FundamentalGroup.exists_loop c
  ·
    change (U.along (p.symm.trans (ℓ.trans p)))⁻¹ = _
    rw [U.along_trans, U.along_trans, PathTransport.along_symm]
    change _ = (U.along p)⁻¹ * (U.along ℓ)⁻¹ * U.along p
    group

/-- The holonomy of a pull-back is conjugate to the homomorphism induced by the map, read at the
base point along any path. -/
theorem holonomyHom_pullTransport_conj {M : Type z} [TopologicalSpace M] (U : PathTransport X G)
    {x₀ : X} (θ : FundamentalGroup X x₀ ≃* G) (hU : U.holonomyHom x₀ = θ.toMonoidHom)
    (f : C(M, X)) (m : M) (p : Path (f m) x₀) (c : FundamentalGroup M m) :
    (pullTransport U f).holonomyHom m c =
      U.along p * θ ((FundamentalGroup.fundamentalGroupMulEquivOfPath p)
        (FundamentalGroup.map f m c)) * (U.along p)⁻¹ := by
  rw [holonomyHom_pullTransport_eq_comp, MonoidHom.comp_apply]
  change _ = U.along p * θ.toMonoidHom _ * (U.along p)⁻¹
  rw [← hU, holonomyHom_mulEquivOfPath]
  group

/-- Conjugate homomorphisms have centralisers of images with as many elements. -/
theorem card_centralizer_range_eq_of_conj {A : Type*} [Group A] {β β' : A →* G} (g : G)
    (h : ∀ a, β' a = g * β a * g⁻¹) :
    Nat.card (Subgroup.centralizer (Set.range β')) =
      Nat.card (Subgroup.centralizer (Set.range β)) := by
  let _ := MonoidHom.conjMulAction A G
  rw [← MonoidHom.stabilizer_conjMulAction, ← MonoidHom.stabilizer_conjMulAction]
  exact (Nat.card_congr (MulAction.stabilizerEquivStabilizer
    (show β' = g • β from MonoidHom.ext h)).toEquiv).symm

section Retract

variable {ι : Type u} [DecidableEq ι] {K : Finset (GridCell ι)} {M : Type z} [TopologicalSpace M]
  {U : PathTransport X G}
  (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.along γ = a)
  (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.along γ = U.along γ' → γ.Homotopic γ')
  (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x))
  (hK : IsComplex K) (e : C(M, support K)) (r : C(support K, M)) (hre : ∀ m, r (e m) = m)
  [LocallyCompactSpace M] [Nonempty X]

include hsurj hinj hπ hK hre

/-- **Components of maps are bundles.**  The path components of the space of maps correspond to
the isomorphism classes of principal bundles, the component of `f` to the bundles whose path
transport is a gauge transform of the pull-back along `f`. -/
theorem exists_zerothHomotopy_equiv_isoClass [LocallyPathConnectedSpace M]
    (hM : SemilocallySimplyConnected M) :
    ∃ Φ : ZerothHomotopy C(M, X) ≃
        Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundle G M)),
      ∀ (f : C(M, X)) (P : FiniteGauge.PrincipalBundle G M) (S : ∀ x, P.proj ⁻¹' {x}),
        Φ (ZerothHomotopy.mk f) = Quotient.mk _ P ↔
          IsIsomorphic (pullTransport U f) (P.toPathTransport S) := by
  obtain ⟨Φ, hΦ⟩ := exists_zerothHomotopy_equiv_gaugeClass hsurj hinj hπ hK e r hre
  obtain ⟨Ψ, hΨ⟩ := exists_isoClass_equiv_gaugeClass (G := G) hM
  refine ⟨Φ.trans Ψ.symm, fun f P S => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq, hΦ, hΨ P S]
  exact Quotient.eq

/-- **Components and conjugacy classes.**  On a path connected source the path components of the
space of maps correspond to the conjugacy classes of homomorphisms of the fundamental group, the
component of a map to the class of the homomorphism that it induces. -/
theorem exists_zerothHomotopy_equiv_conjClass [PathConnectedSpace M] {x₀ : X}
    (θ : FundamentalGroup X x₀ ≃* G) (hU : U.holonomyHom x₀ = θ.toMonoidHom) (m : M) :
    ∃ Φ : ZerothHomotopy C(M, X) ≃ @MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) _
        (MonoidHom.conjMulAction (FundamentalGroup M m) G),
      ∀ (f : C(M, X)) (p : Path (f m) x₀), Φ (ZerothHomotopy.mk f) =
        (Quotient.mk'' (θ.toMonoidHom.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          p).toMonoidHom.comp (FundamentalGroup.map f m))) :
          @MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) _
            (MonoidHom.conjMulAction (FundamentalGroup M m) G)) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup M m) G
  obtain ⟨Φ, hΦ⟩ := exists_zerothHomotopy_equiv_gaugeClass hsurj hinj hπ hK e r hre
  obtain ⟨Ψ, hΨ⟩ := exists_gaugeClass_equiv_conjClass (G := G) m
  refine ⟨Φ.trans Ψ, fun f p => ?_⟩
  rw [Equiv.trans_apply, hΦ, hΨ]
  refine Quotient.sound' ((MonoidHom.mem_orbit_conjMulAction_iff _ _).2
    ⟨U.along p, fun c => ?_⟩)
  rw [holonomyHom_pullTransport_conj U θ hU f m p c]
  rfl

variable [Fintype ι]

/-- The weight of a map is the reciprocal of the order of the centraliser of the image of the
homomorphism that it induces. -/
theorem homotopyWeight_eq_one_div [PathConnectedSpace M] {x₀ : X}
    (θ : FundamentalGroup X x₀ ≃* G) (hU : U.holonomyHom x₀ = θ.toMonoidHom) (m : M)
    (f : C(M, X)) (p : Path (f m) x₀) :
    homotopyWeight C(M, X) f = 1 / (Nat.card (Subgroup.centralizer (Set.range
      (θ.toMonoidHom.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        p).toMonoidHom.comp (FundamentalGroup.map f m))))) : ℚ) := by
  rw [homotopyWeight_continuousMap hsurj hinj hπ hK e r hre f, card_gauge_stabilizer _ m]
  congr 2
  refine card_centralizer_range_eq_of_conj (U.along p) fun c => ?_
  rw [holonomyHom_pullTransport_conj U θ hU f m p c]
  rfl

end Retract

/-- **Naturality.**  If the pull-back along `f` is, up to a gauge transformation, the path
transport of `P`, then the pull-back along `f ∘ φ` is that of the pull-back bundle `φ^* P`. -/
theorem pullback_class_eq {M N : Type z} [TopologicalSpace M] [TopologicalSpace N]
    {U : PathTransport X G} (f : C(M, X)) (φ : C(N, M)) (P : FiniteGauge.PrincipalBundle G M)
    (S : ∀ x, P.proj ⁻¹' {x}) (h : IsIsomorphic (pullTransport U f) (P.toPathTransport S)) :
    IsIsomorphic (pullTransport U (f.comp φ))
      ((P.pullback φ).toPathTransport
        (P.pullbackPoints φ S)) := by
  obtain ⟨k, hk⟩ := (PathTransport.isIsomorphic_iff_gauge _ _).mp h
  refine (PathTransport.isIsomorphic_iff_gauge _ _).mpr ⟨k ∘ φ, ?_⟩
  change (P.pullback φ).toPathTransport (P.pullbackPoints φ S) = _
  rw [P.toPathTransport_pullbackPoints φ S, hk]
  exact PathTransport.ext' fun _ => rfl

end CatLib.HomotopyFinite
