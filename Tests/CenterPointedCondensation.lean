/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:05:12 +08:00
-/
import CatLib.FusionCategory.Center.PointedCondensation
import CatLib.FusionCategory.Center.MoritaUnits

/-! The support computation, evaluation pairing, and actual pointed condensation. -/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.FusionCenter
open scoped Classical

noncomputable section

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive D] [HasKernels D]
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) {X : C} {Y : D} [Simple (F.obj X)] [Simple Y]

include a in
example : Nontrivial (X ⟶ R.obj Y) ↔ Nonempty (F.obj X ≅ Y) :=
  nontrivial_hom_rightAdjoint_iff a

include a in
example (k : Type*) [Field k] [Preadditive C] [Linear k C] [Linear k D]
    [F.Additive] [F.Linear k] [HasScalarEnd k Y] :
    Module.finrank k (X ⟶ R.obj Y) = if Nonempty (F.obj X ≅ Y) then 1 else 0 :=
  LinearAdjunction.finrank_hom_simple k a
end

section
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
universe w v

example (h : AreCategoricallyMoritaEquivalent.{w,v} k C D) :
    Nat.card (TensorIdentityAut C) * Nat.card (innerHom k C).ker =
      Nat.card (TensorIdentityAut D) * Nat.card (innerHom k D).ker :=
  h.kernel_orders

example (h : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    (i : Function.Injective (innerHom k C)) (j : Function.Injective (innerHom k D)) :
    Nonempty (TensorIdentityAut C ≃* TensorIdentityAut D) :=
  h.identity_auts i j
end

section
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
attribute [local instance] centerRigid

example (x : (Skeleton (Center C))ˣ) :
    Module.finrank k (PointedBraiding.rep x ⟶ (canonicalAlgebra k C).X) = 1 ↔
      ∃! s : TensorIdentityAut C, unitLifts C s = x :=
  canonicalAlgebra_multiplicity_one_iff k C x

example [IsFusionCategory k (Center C)] :
    letI := FusionCategory.ofExisting k (Center C)
    (canonicalAlgebra_lagrangian_of_isFusion k C).1.invertibleSupport =
      (forgetUnits C).ker := canonicalAlgebra_support k C

variable [IsFusionCategory k (Center C)]
attribute [local instance] fusionOfCenter centerCondensableAction

example :
    (canonicalCondensable k C).pointedPart = ⊥ ↔ Function.Injective (forgetUnits C) :=
  pointedPart_canonical_eq_bot_iff k C

example : (canonicalCondensable k C).pointedPart.fpDim = Nat.card (forgetUnits C).ker :=
  fpDim_pointedPart_canonical k C

example (g : BraidedAutEquivClass k (Center C)) :
    g ∈ MulAction.stabilizer (BraidedAutEquivClass k (Center C))
        (canonicalCondensable k C).pointedPart ↔
      (forgetUnits C).ker.map (BraidedAutEquivClass.invertibleAction k (Center C) g).toMonoidHom =
        (forgetUnits C).ker :=
  stabilizes_pointedPart_canonical_iff k C g

end

#print axioms CatLib.FusionCenter.pointed_condensation_of_fusion_center
#print axioms CatLib.FusionCenter.map_pointedPart_canonical_iff
#print axioms CatLib.FusionCenter.induction_preserves_forgetUnits_ker
#print axioms CatLib.FusionCenter.canonicalAlgebra_lagrangian_of_isFusion
#print axioms CatLib.FusionCenter.canonicalAlgebra_support
#print axioms CatLib.FusionCenter.pointed_condensation
#print axioms CatLib.AreCategoricallyMoritaEquivalent.inner_pairing_iff
#print axioms CatLib.AreCategoricallyMoritaEquivalent.perp_forget_iff
