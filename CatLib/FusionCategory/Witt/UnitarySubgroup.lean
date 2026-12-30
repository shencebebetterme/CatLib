/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:36:42 +08:00
-/
module

public import CatLib.FusionCategory.Witt.UnitaryModels
public import CatLib.FusionCategory.Signature.Minimal
public import CatLib.FusionCategory.Pointed.Unitarity
public import CatLib.FusionCategory.Pointed.TrivialFormFiber

/-! # Witt classes with a unitary representative

A class belongs to this subgroup when it has a representative carrying
a compatible dagger. Equivalently some representative is tensor equivalent
to a unitary fusion category. The subgroup lies in the pseudo-unitary
subgroup used for positive central charges.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace Witt

theorem exists_unitary_representative {x : WittGroup ℂ} :
    (∃ X : Model ℂ, classOf X = x ∧ HasUnitary X) ↔
      ∃ X : Model ℂ, classOf X = x ∧ Nonempty (UnitaryModel X.C) := by
  constructor
  · rintro ⟨X,e,u⟩
    exact ⟨X,e,u.unitaryModel⟩
  · rintro ⟨X,e,u⟩
    obtain ⟨M,d,⟨E⟩⟩ := X.unitaryModel_iff_exists_wittModel.mp u
    exact ⟨M,(of_equivalence (X := X) (Y := M) E).symm.trans e,d⟩

/-- Classes represented by unitary nondegenerate braided fusion categories. -/
def unitarizableSubgroup : AddSubgroup (WittGroup ℂ) where
  carrier := {x | ∃ X : Model ℂ, classOf X = x ∧ HasUnitary X}
  zero_mem' := by
    let := FiniteVectorSpaces.pointedFusion ℂ
    exact exists_unitary_representative.mpr
      ⟨vec ℂ,vec_zero,PointedFusionCategory.unitaryModel (FGModuleCat.{0} ℂ)⟩
  add_mem' := by
    rintro _ _ ⟨X,rfl,x⟩ ⟨Y,rfl,y⟩
    exact ⟨X.tensor Y,tensor_class X Y,x.tensor y⟩
  neg_mem' := by
    rintro _ ⟨X,rfl,x⟩
    exact ⟨X.reverse,reverse_class X,x⟩

theorem mem_unitarizableSubgroup_iff {x : WittGroup ℂ} :
    x ∈ unitarizableSubgroup ↔
      ∃ X : Model ℂ, classOf X = x ∧ Nonempty (UnitaryModel X.C) :=
  exists_unitary_representative

theorem unitarizableSubgroup_le : unitarizableSubgroup ≤ Signature.unitary := by
  rintro _ ⟨X,e,u⟩
  exact ⟨X,e,u.pseudoUnitary⟩

end Witt

namespace NondegenerateBraidedFusion
variable (X : NondegenerateBraidedFusion ℂ)

theorem wittClass_mem_unitarizable (u : Nonempty (UnitaryModel X.C)) :
    X.wittClass ∈ Witt.unitarizableSubgroup := by
  obtain ⟨M,d,⟨E⟩⟩ := X.unitaryModel_iff_exists_wittModel.mp u
  exact ⟨M,(X.wittClass_eq (M := M) E.symm).symm,d⟩

end NondegenerateBraidedFusion
end CatLib
