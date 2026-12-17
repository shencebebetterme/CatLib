/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:03:07 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.VacuumNorm
public import CatLib.FusionCategory.Finiteness.AssociatorLocus
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion
public import CatLib.FusionCategory.Deformation.AssociatorFiniteness
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # Rigidity of a bounded specialization of vertex coordinates

The product of opposite vacuum entries is the inverse squared norm
of the simple line. A gauge change preserves this product. If both
entries lie in the base ring and the old product is a unit there,
each entry remains invertible on reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k]

theorem inverseNorm_gauge (P Q : N.RigidForm k)
    (h : Q.data ∈ MulAction.orbit (N.VertexGauge k) P.data) (a : I) :
    Q.inverseNorm a = P.inverseNorm a := by
  obtain ⟨E,lin,⟨mon⟩,he⟩ := P.data.equivalent_lines_of_mem_orbit h
  let := P.rigid
  let := Q.rigid
  let := P.fusion
  let := Q.fusion
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : Simple (Q.line a) := GradedVec.simple_line k a
  let := FiniteAbelianCategory.finite_simples (C := Q.Space) (k := k)
  let := Fintype.ofFinite (SimpleClass Q.Space)
  let i := SimpleClass.of (Q.line a)
  let e : i.rep ≅ Q.line a := SimpleClass.repOfIso _
  let s := simpleDoubleDualIso k i
  let X := P.line a
  let Y := P.line (P.dual a)
  let A : ExactPairing X Y := P.pairing a (P.dual a) rfl
  let B : ExactPairing Y X := P.pairing (P.dual a) a (P.invol a).symm
  apply inv_injective
  rw [← Q.pairing_norm, ← P.pairing_norm, pairingNorm_eq_of_iso k _ _ e s]
  exact (pairingNorm_eq_of_iso k (mapExactPairing E.functor X Y)
    (mapExactPairing E.functor Y X) (e ≪≫ (he a).some.symm) s).symm.trans
      (pairingNorm_map k E.functor (a := A) (b := B))

variable {R : Type} [CommRing R] (f : R →+* k) (hf : Function.Injective f)
    (P : N.RigidForm R) (A : N.Recoupling R)
    (h : A.map f ∈ MulAction.orbit (N.VertexGauge k) (P.map f).data)

include hf h in
theorem bounded_rigidForm :
    ∃ Q : N.RigidForm R, Q.data = A ∧ Q.dual = P.dual := by
  obtain ⟨rig⟩ := N.mem_fusionLocus_of_mem_orbit k ⟨(P.map f).rigid⟩ h
  let D := (A.map f).rigidForm P.dual P.invol P.uniqueVac
  have eq (a : I) : A.F a (P.dual a) a a N.vacuum N.vacuum *
      A.F (P.dual a) (P.dual (P.dual a)) (P.dual a) (P.dual a) N.vacuum N.vacuum =
        P.inverseNorm a := by
    apply hf
    rw [map_mul, ← P.inverseNorm_map]
    exact inverseNorm_gauge (P.map f) D h a
  refine ⟨⟨A,P.dual,P.invol,P.uniqueVac,?_,?_⟩,rfl,rfl⟩
  · intro a
    exact isUnit_of_mul_isUnit_left ((eq a).symm ▸ P.isUnit_inverseNorm a)
  · intro a
    exact hf (D.snake a)

end CatLib.Frobenius
