/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:56:50 +08:00
-/
import CatLib.TQFT.DijkgraafWitten

/-! # State sum, phase and untwisted normalization -/

open CategoryTheory CatLib CatLib.FiniteGauge

variable {G X : Type*} [Group G] [Finite G] [TopologicalSpace X]
  (T : TriangulationB X) (o : T.Orientation 3)
  {ω : G → G → G → Circle} (hω : IsAssociatorCocycle ω)

include hω in
example :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundle G X))) ∧
    (∀ P : PrincipalBundle G X, Finite (Aut P)) ∧
    (∀ P Q : PrincipalBundle G X, IsIsomorphic P Q → P.action o hω = Q.action o hω) ∧
    T.dijkgraafWitten o ω = twistedPartitionFunction o hω :=
  ⟨finite_isoClass_of_triangulation T, PrincipalBundle.finite_aut_of_triangulation T,
    fun _ _ h => PrincipalBundle.action_eq_of_isIsomorphic h o hω,
    dijkgraafWitten_eq_twistedPartitionFunction o hω⟩

example [PathConnectedSpace X] [LocallyPathConnectedSpace X] (x : X)
    (hX : SemilocallySimplyConnected X) :
    T.dijkgraafWitten o (fun _ _ _ : G => (1 : Circle)) =
      (Nat.card (FundamentalGroup X x →* G) : ℂ) / Nat.card G := by
  rw [dijkgraafWitten_one, partitionFunction_eq_card_div_card hX x]
  simp

#print axioms TriangulationB.coboundary_coboundary
#print axioms CatLib.FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction
#print axioms CatLib.FiniteGauge.dijkgraafWitten_eq_of_cohomologous
#print axioms CatLib.FiniteGauge.dijkgraafWitten_one
