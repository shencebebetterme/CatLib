/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:03:19 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.ScalarDescent
public import CatLib.FusionCategory.GoodReduction.SplitDimension
public import CatLib.FusionCategory.GoodReduction.RigidLift

/-! # Lifting a rigid recoupling over an arbitrary residue field

After scalar extension to the algebraic closure, fourth-degree exactness
and third-degree infinitesimal rigidity follow from nonzero categorical
dimension. Both criteria descend by linear retraction. All actual lifting
steps are then over the given base ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.RigidForm
open CategoryTheory IsLocalRing FusionCenter CatLib.FusionMultiplicity.PentagonCoordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 870000

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [Field k]

private theorem criteria_algClosed [IsAlgClosed k] (P : N.RigidForm k) (hd : P.dimension ≠ 0) :
    PentagonCoordinates.Exact N P.data.F ∧ P.data.InfinitesimallyRigid := by
  let := P.rigid
  let := P.fusion
  let := SimpleClass.fintype k P.Space
  let t := simpleDoubleDualIso (C := P.Space) k
  let e : P.Space ≌ P.Space := CategoryTheory.Equivalence.refl
  let : e.functor.Linear k := inferInstanceAs ((𝟭 P.Space).Linear k)
  let : e.functor.Monoidal := inferInstanceAs ((𝟭 P.Space).Monoidal)
  have ht : categoricalDimOfIso k t ≠ 0 := by
    rw [← P.dimension_equivalence (split_of_isAlgClosed P.Space k) e t]
    exact hd
  exact ⟨P.data.fourth_exact_of_dimension_ne_zero t ht,
    P.data.infinitesimallyRigid_of_dimension_ne_zero t ht⟩

/-- Vanishing of the two obstructions for a rigid form over any field. -/
theorem lifting_criteria (P : N.RigidForm k) (hd : P.dimension ≠ 0) :
    PentagonCoordinates.Exact N P.data.F ∧ P.data.InfinitesimallyRigid := by
  let K := AlgebraicClosure k
  let i := algebraMap k K
  have he : (P.map i).dimension ≠ 0 := by rw [dimension_map]; exact (map_ne_zero i).mpr hd
  obtain ⟨h₄,h₃⟩ := criteria_algClosed (P.map i) he
  exact ⟨PentagonCoordinates.Exact.descend (K := K) h₄,
    Recoupling.InfinitesimallyRigid.descend (K := K) h₃⟩

/-- EGNO 9.16.1 in rigid coordinates, without assuming algebraic closure. -/
theorem exists_unique_lift_of_dimension
    {R : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (f : R →+* k) (surj : Function.Surjective f)
    (P : N.RigidForm k) (hd : P.dimension ≠ 0) :
    ∃ A : N.RigidForm R, A.map f = P ∧ ∀ B : N.RigidForm R, B.map f = P →
      ∃ u : N.VertexGauge R, mapGauge f u = 1 ∧ u • A.data = B.data := by
  let := f.toAlgebra
  let x := Algebra.ofId R k
  let : IsAdicComplete (RingHom.ker x) R := by
    change IsAdicComplete (RingHom.ker f) R
    rw [ker_eq_maximalIdeal f surj]
    infer_instance
  obtain ⟨he,hr⟩ := P.lifting_criteria hd
  obtain ⟨D,hD⟩ := adic_lift x surj P.data (normalized P.data) he
  obtain ⟨A,_,hA⟩ := rigid_of_reduction f surj P D hD
  refine ⟨A,hA,?_⟩
  intro B hB
  have ha : A.data.map f = P.data := congrArg data hA
  exact Recoupling.gauge_of_common_reduction f surj A.data B.data
    ((congrArg data hB).trans ha.symm) (by rw [ha]; exact hr)

end CatLib.FusionMultiplicity.Rules.RigidForm
