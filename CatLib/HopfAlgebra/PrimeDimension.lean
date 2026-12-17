/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:11:33 +08:00
-/
module

public import CatLib.HopfAlgebra.PrimeDimensionLemmas
public import CatLib.HopfAlgebra.IntegralPairingNakayama
public import CatLib.HopfAlgebra.QuantumDouble.RadfordFourth
public import CatLib.TensorCategory.Reconstruction.SmallBialgebra
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Semisimplicity of Hopf algebras of prime dimension (EGNO 9.14.7)

A nontrivial group-like of either the algebra or its dual forces the
squared antipode to be the identity. In the remaining odd-dimensional
case Radford's formula makes the squared antipode an involution.
Its trace is nonzero, and the Larson–Radford criterion applies.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDimension
open Module Coalgebra HopfAlgebra MonoidAlgebra WithConv QuantumDouble
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u v

variable (k : Type u) [Field k]
section Cyclic
variable (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- With a nontrivial group-like over the ground field the cyclic group
algebra conclusion already holds in arbitrary characteristic. -/
def cyclicGroupAlgebraEquiv (hp : (finrank k H).Prime) [Nontrivial (GroupLike k H)] :
    MonoidAlgebra k (Multiplicative (ZMod (finrank k H))) ≃ₐc[k] H := by
  rw [← card_groupLike_eq_finrank k H hp]
  exact (MonoidAlgebra.domCongrBialgEquiv k k (zmodCyclicMulEquiv (isCyclic_groupLike k H hp))).trans
    (groupAlgebraEquiv k H hp)

/-- When the group-like elements span, their antipode formula determines
the square of the antipode on the entire algebra. -/
theorem antipode_sq_of_groupLike (hp : (finrank k H).Prime) [Nontrivial (GroupLike k H)] :
    antipode k (A := H) ^ 2 = 1 := by
  let e := groupAlgebraEquiv k H hp
  let b := (MonoidAlgebra.basis (GroupLike k H) k).map e.toLinearEquiv
  apply b.ext
  intro g
  change antipode k (antipode k (e (MonoidAlgebra.basis _ k g))) = e (MonoidAlgebra.basis _ k g)
  rw [groupAlgebraEquiv_basis]
  exact g.isGroupLikeElem_val.antipode_antipode

end Cyclic

section Small
variable (H : Type u) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
attribute [local instance] dualCopHopfAlgebra

/-- A nontrivial character also forces involutivity: the characters span the
dual and each one is fixed under precomposition with the squared antipode. -/
theorem antipode_sq_of_dual_groupLike (hp : (finrank k H).Prime) [Nontrivial (GroupLike k D)] :
    antipode k (A := H) ^ 2 = 1 := by
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
  have dim : finrank k D = finrank k H :=
    (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq.trans (Subspace.dual_finrank_eq ..)
  have pd : (finrank k D).Prime := dim.symm ▸ hp
  let e := groupAlgebraEquiv k D pd
  let b := ((MonoidAlgebra.basis (GroupLike k D) k).map e.toLinearEquiv).map
    (WithConv.linearEquiv k (Module.Dual k H))
  refine LinearMap.ext fun x => (Module.evalEquiv k H).injective (b.ext fun g => ?_)
  change (e (MonoidAlgebra.basis _ k g)).ofConv (antipode k (antipode k x)) =
    (e (MonoidAlgebra.basis _ k g)).ofConv x
  rw [groupAlgebraEquiv_basis]
  exact IntegralPairing.character_antipode_sq k H (characterAlgHom k H g) x

private theorem fourth_of_trivial [Subsingleton (GroupLike k H)] [Subsingleton (GroupLike k D)] :
    antipode k (A := H) ^ 4 = 1 := by
  refine LinearMap.ext fun x => ?_
  change antipode k (antipode k (antipode k (antipode k x))) = x
  rw [radford_fourth, Subsingleton.elim (drinfeldDistinguished k H) 1,
    Subsingleton.elim (drinfeldCharacter k H) 1,inv_one,GroupLike.val_one,one_mul,mul_one]
  apply (Module.evalEquiv k H).injective
  refine LinearMap.ext fun f => ?_
  simpa using winding_pair k H 1 x (toConv f)

private theorem trace_ne_zero [CharZero k] (hp : (finrank k H).Prime) :
    LinearMap.trace k H (antipode k ^ 2) ≠ 0 := by
  have of_sq (sq : antipode k (A := H) ^ 2 = 1) : LinearMap.trace k H (antipode k ^ 2) ≠ 0 := by
    rw [sq,LinearMap.trace_one]
    exact_mod_cast hp.ne_zero
  rcases hp.eq_two_or_odd' with dim | odd
  · exact of_sq (antipode_sq_of_commute k H (commute_of_finrank_two k (Bialgebra.counitAlgHom k H) dim))
  cases subsingleton_or_nontrivial (GroupLike k H)
  · cases subsingleton_or_nontrivial (GroupLike k D)
    · apply trace_ne_zero_of_involution k _ _ odd
      rw [← pow_mul]
      exact fourth_of_trivial k H
    · exact of_sq (antipode_sq_of_dual_groupLike k H hp)
  · exact of_sq (antipode_sq_of_groupLike k H hp)

end Small

variable (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [CharZero k]

/-- Semisimplicity in the Kac–Zhu theorem, without a splitting field
assumption or a restriction on the universe of the algebra. -/
theorem isSemisimpleRing (hp : (finrank k H).Prime) : IsSemisimpleRing H := by
  let A := (FiniteBialgebra.ofLarge k H).A
  let e := FiniteBialgebra.shrinkEquiv k H
  let := transportHopfAlgebra e
  have pd : (finrank k A).Prime := e.toLinearEquiv.finrank_eq.symm ▸ hp
  exact e.toAlgEquiv.toRingEquiv.isSemisimpleRing_iff.mp
    ((IntegralPairing.larson_radford k A).mpr (trace_ne_zero k A pd)).1

end CatLib.PrimeDimension

