/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:40:34 +08:00
-/
import CatLib.Topology.Pachner.BistellarChain
import CatLib.Topology.Pachner.BistellarInvariance

/-! The two directions of Pachner's theorem on geometric triangulations. -/

open PreAbstractSimplicialComplex Geometry.SimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
  {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {F : Type*} [AddCommGroup F] [Module ℝ F] [DecidableEq F]
  {M : Geometry.SimplicialComplex ℝ E} {N : Geometry.SimplicialComplex ℝ F}
  {n : ℕ}

example (hK : K.faces.Finite) (φ : PLEquiv K.realization M) (ψ : PLEquiv L.realization N)
    (h : ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (fun X Y =>
        IsBistellarMoveOfDim n X Y ∨ IsBistellarMoveOfDim n Y X ∨ IsIsomorphic X Y) K K' ∧
      IsIsomorphic K' L) : Nonempty (PLEquiv M N) := by
  obtain ⟨e⟩ := Pachner.nonempty_plEquiv_of_bistellar_chain hK h
  exact ⟨(φ.symm.trans e).trans ψ⟩

example [Infinite V] (hM : M.IsCombinatorialManifold n)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (φ : PLEquiv K.realization M) (ψ : PLEquiv L.realization N)
    (h : Nonempty (PLEquiv M N)) :
    ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (IsBistellarMoveOfDim n) K K' ∧ IsIsomorphic K' L :=
  Pachner.exists_bistellar_chain_of_plEquiv hM hK hL φ ((φ.trans h.some).trans ψ.symm)

#print axioms Pachner.exists_bistellar_chain_of_plEquiv
#print axioms Pachner.nonempty_plEquiv_of_bistellar_chain
