/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:33:22 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Lift
public import CatLib.FusionCategory.Indicators.PivotalCover
public import CatLib.FusionCategory.Center.Pivotal
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.TensorCategory.Center.Finite

/-! # The pivotal adjoint object of a finite tensor category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RigidCategory C] [RigidCategory D]

theorem forget_dual (Z : Center C) :
    (dualComparison (Center.forget C) Z).inv = 𝟙 (Z.1ᘁ : C) := by
  have h := comparison_cap (Center.forget C) Z
  change _ ▷ Z.1 ≫ ε_ Z.1 (Z.1ᘁ) = 𝟙 _ ≫ ε_ Z.1 (Z.1ᘁ) ≫ 𝟙 _ at h
  rw [id_comp,comp_id] at h
  apply (cancel_mono (λ_ (Z.1ᘁ : C)).inv).mp
  erw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,h,id_comp]
  simpa using! (tensorRightHomEquiv_whiskerRight_comp_evaluation
    (X := Z.1) (𝟙 (Z.1ᘁ : C)))

theorem forget_double (Z : Center C) :
    (doubleComparison (Center.forget C) Z).hom = 𝟙 ((doubleDual C).obj Z.1) := by
  have e : (dualComparison (Center.forget C) Z).hom = 𝟙 (Z.1ᘁ : C) := by
    apply (cancel_epi (dualComparison (Center.forget C) Z).inv).mp
    erw [Iso.inv_hom_id,comp_id,forget_dual]
    rfl
  simp only [doubleComparison, Iso.trans_hom, Iso.symm_hom,dualIso,e,forget_dual]
  erw [rightAdjointMate_id,id_comp]
  rfl

variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- The adjoint object is obtained by lifting central coinduction and
applying it to the tensor unit with its canonical pivotal component. -/
def adjoint : PivotalPair C :=
  image (Center.forget C) (coinduce a (𝟙_ (PivotalPair C)))

theorem coinduce_unit (p : PivotalStructure C) :
    (coinduce a (𝟙_ (PivotalPair C))).lift.hom =
      (centerPivotal p).iso.hom.app (I.obj (𝟙_ C)) := by
  let Z := I.obj (𝟙_ C)
  let X : PivotalPair (Center C) := ⟨Z,(centerPivotal p).iso.app Z⟩
  have t := coinduce_iff a X (𝟙_ (PivotalPair C)) (𝟙 Z)
  have h : (image (Center.forget C) X).lift.hom = p.iso.hom.app Z.1 := by
    change p.iso.hom.app Z.1 ≫ (doubleComparison (Center.forget C) Z).hom = _
    rw [forget_double]
    exact comp_id _
  have e := t.mpr (by
    rw [h]
    change _ ≫ (doubleDualUnit (C := C)).hom = _
    rw [← pivotal_unit_component p]
    exact p.iso.hom.naturality _)
  rw [id_comp,CategoryTheory.Functor.map_id,comp_id] at e
  exact e

/-- Theorem 6.1 holds already at the level of pivotal objects. -/
theorem adjoint_pivotal (p : PivotalStructure C) :
    adjoint a = ⟨(I.obj (𝟙_ C)).1, p.iso.app (I.obj (𝟙_ C)).1⟩ := by
  refine congrArg (fun i => (⟨(I.obj (𝟙_ C)).1,i⟩ : PivotalPair C)) (Iso.ext ?_)
  change (coinduce a (𝟙_ (PivotalPair C))).lift.hom.f ≫
    (doubleComparison (Center.forget C) (I.obj (𝟙_ C))).hom = _
  rw [coinduce_unit a p,forget_double]
  exact comp_id _

def finiteAdjoint (k : Type*) [Field k] (E : Type*) [Category* E]
    [FiniteMultitensorCategory k E] : PivotalPair E :=
  adjoint (CentralEnd.finiteAdjunction k E).2

end CatLib.FusionCenter.PivotalPair
