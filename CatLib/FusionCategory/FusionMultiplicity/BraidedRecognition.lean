/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:43:02 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.BraidingReconstruction
public import CatLib.FusionCategory.Deformation.AssociatorBasedRing
public import CatLib.CategoryTheory.Monoidal.BraidingEquivalence

/-! # Recovering a labelled braided recoupling

Extract both recoupling matrices and crossing matrices from a split
braided fusion category with the prescribed slot counts. The equivalence
remembers every label. The duality used to normalize the vacuum coefficients
need only have the specified single vacuum channels.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory
universe z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] (N : Rules I M) {C : Type*} [Category.{z} C] [FusionCategory k C] [BraidedCategory C]

/-- The equivalence to a graded model sends each given label to the
homogeneous line of the same degree. No rigidity, braiding or equivalence
is supplied as part of the numerical output `P,B`. -/
theorem exists_braided_recoupling (e : I ≃ SimpleClass C) (split : IsSplit k C)
    (hmul : ∀ a b c : I, fusionMultiplicity k (e a).rep (e b).rep (e c).rep =
      Fintype.card (N.Slot a b c))
    (dual : I → I) (inv : Function.Involutive dual)
    (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot)) :
    ∃ (P : N.RigidForm k) (B : BraidingSymbols P.data), P.dual = dual ∧
      letI := P.data.braidingEquiv.symm B
      ∃ F : LinearBraidedEquivalence k C P.Space,
        e.trans (SimpleClass.equivOfEquivalence F.equiv) = GradedVec.simpleClassEquiv k := by
  obtain ⟨A,E,L,⟨m⟩,labels⟩ := N.exists_recoupling_of_multiplicities k e split hmul
  let P := @Recoupling.rigidForm _ _ _ _ _ _ _ _ _ A
    (rigidCategoryOfEquivalence E.toAdjunction) dual inv vac
  let := E.functor.additive_of_preserves_binary_products
  let b := BraidingTransport.along E (inferInstance : BraidedCategory C)
  refine ⟨P,A.braidingEquiv b,rfl,?_⟩
  change letI := A.braidingEquiv.symm (A.braidingEquiv b)
         ∃ F : LinearBraidedEquivalence k C A.Space,
           e.trans (SimpleClass.equivOfEquivalence F.equiv) = GradedVec.simpleClassEquiv k
  rw [A.braidingEquiv.symm_apply_apply]
  let := b
  refine ⟨(BraidingTransport.linear k E (inferInstance : BraidedCategory C)).symm, ?_⟩
  ext i
  apply (SimpleClass.equivOfEquivalence E).symm_apply_eq.mpr
  exact (SimpleClass.eq_of_iso (a := SimpleClass.equivOfEquivalence E (GradedVec.simpleClassEquiv k i))
    (SimpleClass.mapRepIso E.functor (GradedVec.simpleClassEquiv k i) ≪≫
      E.functor.mapIso (SimpleClass.repOfIso (GradedVec.line k i)) ≪≫ (labels i).some)).symm

end CatLib.FusionMultiplicity.Rules
