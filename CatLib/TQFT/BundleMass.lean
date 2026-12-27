/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Homotopy.ClassifyingBundles
public import CatLib.Topology.Covering.Framing
public import CatLib.TQFT.FiniteGauge

@[expose] public section

/-! # Homotopy mass and principal bundles without a connectedness assumption -/

open CategoryTheory Topology MulOpposite

namespace CatLib.FiniteGauge.PrincipalBundle

variable {G M : Type*} [Group G] [TopologicalSpace M] [LocallyPathConnectedSpace M]

/-- The automorphisms of a principal bundle act on a framing by exactly the
gauge transformations that preserve its transport. -/
theorem card_aut_eq_card_stabilizer (P : PrincipalBundle G M) (S : ∀ x, P.proj ⁻¹' {x}) :
    Nat.card (Aut P) =
    Nat.card {k : M → G // (P.toPathTransport S).gauge k = P.toPathTransport S} := by
  let hp := P.isQuotientCoveringMap
  let k : Aut P → M → G := fun a x =>
    unop (hp.fiberEquivGroup (S x) (a.asIso.hom.mapPoints S x))
  have hk (a : Aut P) (x : M) : op (k a x) • (S x : P.TotalSpace) = a.asIso.hom.toFun (S x) :=
    hp.fiberEquivGroup_smul_self (S x)
  have hfix (a : Aut P) : (P.toPathTransport S).gauge (k a) = P.toPathTransport S := by
    rw [← P.toPathTransport_smul, ← toPathTransport_mapPoints a.asIso.hom S]
    exact congrArg P.toPathTransport (funext fun x => Subtype.ext (hk a x))
  refine Nat.card_eq_of_bijective (fun a => ⟨k a, hfix a⟩) ⟨?_, ?_⟩
  · intro a b h
    have h' : k a = k b := congrArg Subtype.val h
    apply Aut.ext
    apply Iso.ext
    refine hom_ext_of_framing id (fun x => ⟨x, Joined.refl x⟩) S fun x => ?_
    rw [← hk a, ← hk b, h']
  · rintro ⟨g, hg⟩
    rw [← P.toPathTransport_smul] at hg
    obtain ⟨φ, hφ⟩ := exists_hom_mapPoints_eq S _ hg.symm
    refine ⟨Aut.of (asIso φ), Subtype.ext (funext fun x => ?_)⟩
    change unop (hp.fiberEquivGroup (S x) (φ.mapPoints S x)) = g x
    rw [hφ]
    exact congrArg unop ((hp.fiberEquivGroup_eq_iff _ _ (op (g x))).mpr rfl)

end CatLib.FiniteGauge.PrincipalBundle

namespace CatLib.HomotopyFinite

open FiniteGauge

variable {X G M : Type*} [TopologicalSpace X] [Nonempty X] [Group G]
  [TopologicalSpace M] [LocallyCompactSpace M] [LocallyPathConnectedSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Finset (GridCell ι)}

/-- The homotopy cardinality of the mapping space is the principal bundle partition
function. The comparison is term by term and works on disconnected sources. -/
theorem homotopyCardinality_eq_partitionFunction {U : PathTransport X G}
    (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.along γ = a)
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.along γ = U.along γ' → γ.Homotopic γ')
    (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x))
    (hK : IsComplex K) (e : C(M, support K)) (r : C(support K, M)) (hre : ∀ m, r (e m) = m)
    (hM : SemilocallySimplyConnected M) :
    homotopyCardinality C(M, X) = partitionFunction G M := by
  obtain ⟨Φ, hΦ⟩ := exists_zerothHomotopy_equiv_isoClass hsurj hinj hπ hK e r hre hM
  unfold homotopyCardinality partitionFunction groupoidCardinality
  refine finsum_eq_of_bijective Φ Φ.bijective fun c => ?_
  obtain ⟨P, S, hS⟩ := PrincipalBundle.exists_toPathTransport_eq hM (pullTransport U c.out)
  have hP : Φ c = Quotient.mk _ P := by
    apply (congrArg Φ (Quotient.out_eq c)).symm.trans
    apply (hΦ _ P S).mpr
    rw [hS]
    exact ⟨Iso.refl _⟩
  rw [hP, homotopyWeight_continuousMap hsurj hinj hπ hK e r hre]
  change _ = 1 / (Nat.card (Aut P) : ℚ)
  rw [P.card_aut_eq_card_stabilizer S, hS]

end CatLib.HomotopyFinite
