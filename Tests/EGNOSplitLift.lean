/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:04:57 +08:00
-/
import CatLib.FusionCategory.GoodReduction.SplitLift

open CatLib CategoryTheory IsLocalRing CatLib.FusionMultiplicity.Rules

section Reconstruction
universe z
variable {I k : Type z} [Field k] [Fintype I] [DecidableEq I]
    {C : Type*} [Category.{z} C] [FusionCategory k C] (split : IsSplit k C)

example : Nonempty (RecouplingPresentation k C) :=
  ⟨FusionCategory.splitRecouplingPresentation split⟩

example (e : I ≃ SimpleClass C) (i : I) :
    Nonempty ((FusionCategory.splitRecouplingPresentationOn split e).equiv.functor.obj
      (GradedVec.line k i) ≅ (e i).rep) :=
  ⟨FusionCategory.splitRecouplingPresentationOnLineIso split e i⟩

#print axioms BasedRingData.rigidFormOfPresentation
#print axioms FusionCategory.splitRecouplingPresentationOn
#print axioms FusionCategory.splitRecouplingPresentationOnLineIso
end Reconstruction

section Descent
universe z
variable {I : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : FusionMultiplicity.Rules I M}

example {R S : Type z} [CommRing R] [CommRing S] (g : R →+* S) [IsLocalHom g]
    (A : N.Recoupling R) (D : {D : N.RigidForm S // D.data = A.map g}) :
    ((RigidForm.fiberEquiv g A).symm D).val.dual = D.val.dual := rfl

example {k K : Type z} [Field k] [Field K] (g : k →+* K) (A : N.Recoupling k)
    (d : I → I) (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot)) :
    Nonempty (RigidCategory (A.map g).Space) ↔ Nonempty (RigidCategory A.Space) :=
  A.nonempty_rigid_map_iff g d hd hv

#print axioms RigidForm.fiberEquiv
#print axioms RigidForm.map_descend
#print axioms Recoupling.nonempty_rigid_map_iff
end Descent

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    (f : R →+* k) (surj : Function.Surjective f) (split : IsSplit k C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0)

include surj split hd

example {K : Type} [Field K] (g : R →+* K) :
    ∃ (P : RecouplingPresentation k C) (A : P.rules.RigidForm R),
      A.map f = P.form ∧ Nonempty (FusionCategory K (A.map g).Space) ∧
      IsSplit K (A.map g).Space ∧
      (∃ e : (A.map f).Space ≌ C, e.functor.Linear k ∧ Nonempty e.functor.Monoidal) ∧
      ∀ B : P.rules.RigidForm R, B.map f = P.form →
        ∃ E : (A.map g).Space ≌ (B.map g).Space,
          E.functor.Linear K ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨P,A,hA,e,h,hu⟩ := FusionCategory.exists_unique_lift_of_split f surj split s hd
  exact ⟨P,A,hA,(h g).1,(h g).2.1,e,fun B hB => (hu B hB).2 g⟩

#print axioms Affine.LiftsResidueTangents.descend
#print axioms CatLib.FusionMultiplicity.PentagonCoordinates.Exact.descend
#print axioms Recoupling.InfinitesimallyRigid.descend
#print axioms FusionCenter.pairingNorm_eq_of_iso_split
#print axioms RigidForm.dimension_equivalence
#print axioms FusionCategory.splitRecouplingPresentation
#print axioms RigidForm.lifting_criteria
#print axioms RigidForm.exists_unique_lift_of_dimension
#print axioms RecouplingPresentation.table_of_lift
#print axioms RecouplingPresentation.exists_unique_lift_of_split
#print axioms FusionCategory.exists_unique_lift_of_split
