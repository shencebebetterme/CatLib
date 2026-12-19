/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:25:29 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Projection

/-! # Pulling individual crossings through a right adjoint -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category TensorFunctor RelativeHalfBraiding RelativeCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {I : D ⥤ C} (a : F ⊣ I) {G : C ⥤ D} (b : I ⊣ G)
  [RigidCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {W : D} {X Y : C}

/-- Pull back one crossing, with no assumption on the rest of the family. -/
def pull (c : W ⊗ F.obj X ≅ F.obj X ⊗ W) : I.obj W ⊗ X ≅ X ⊗ I.obj W :=
  rightFormula a W X ≪≫ I.mapIso c ≪≫ (leftFormula a X W).symm

@[reassoc]
theorem pull_counit (c : W ⊗ F.obj X ≅ F.obj X ⊗ W) :
    (mapCrossing F (pull a c)).hom ≫ F.obj X ◁ a.counit.app W =
      a.counit.app W ▷ F.obj X ≫ c.hom := by
  rw [mapCrossing_hom,assoc,assoc,← leftFormula_counit a,← F.map_comp_assoc]
  simp only [pull,Iso.trans_hom,Iso.symm_hom,assoc,Iso.inv_hom_id,comp_id,
    CategoryTheory.Functor.mapIso_hom,F.map_comp]
  erw [a.counit.naturality,rightFormula_counit_assoc,μ_δ_assoc]
  rfl

theorem pull_unique (c : W ⊗ F.obj X ≅ F.obj X ⊗ W) (d : I.obj W ⊗ X ≅ X ⊗ I.obj W)
    (h : (mapCrossing F d).hom ≫ F.obj X ◁ a.counit.app W =
      a.counit.app W ▷ F.obj X ≫ c.hom) : pull a c = d := by
  apply Iso.ext
  apply (cancel_mono (leftFormula a X W).hom).mp
  apply (a.homEquiv _ _).symm.injective
  apply (cancel_epi (μ F (I.obj W) X)).mp
  simpa only [Adjunction.homEquiv_counit,F.map_comp,assoc,leftFormula_counit,
    mapCrossing_hom] using (pull_counit a c).trans h.symm

def joined (c : W ⊗ F.obj X ≅ F.obj X ⊗ W) (d : W ⊗ F.obj Y ≅ F.obj Y ⊗ W) :
    W ⊗ F.obj (X ⊗ Y) ≅ F.obj (X ⊗ Y) ⊗ W :=
  (whiskerLeftIso W (μIso F X Y)).symm ≪≫ crossTests c d ≪≫ whiskerRightIso (μIso F X Y) W

omit [RigidCategory C] in
@[reassoc] theorem joined_hom (c : W ⊗ F.obj X ≅ F.obj X ⊗ W)
    (d : W ⊗ F.obj Y ≅ F.obj Y ⊗ W) :
    W ◁ μ F X Y ≫ (joined c d).hom = (crossTests c d).hom ≫ μ F X Y ▷ W := by
  exact Iso.hom_inv_id_assoc (whiskerLeftIso W (μIso F X Y)) _

/-- The two projection isomorphisms preserve consecutive crossings. -/
theorem pull_joined (c : W ⊗ F.obj X ≅ F.obj X ⊗ W) (d : W ⊗ F.obj Y ≅ F.obj Y ⊗ W) :
    pull a (joined c d) = crossTests (pull a c) (pull a d) := by
  apply pull_unique
  apply (cancel_epi (F.obj (I.obj W) ◁ μ F X Y)).mp
  rw [← assoc,mapCrossTests,assoc]
  erw [whisker_exchange_assoc (a.counit.app W) (μ F X Y),joined_hom,
    ← whisker_exchange (μ F X Y) (a.counit.app W)]
  symm
  exact crossTests_comm_assoc _ (pull_counit a c).symm (pull_counit a d).symm _

open MonoidalOpposite MonoidalLeftAction Functor.OplaxLeftLinear
open scoped MonoidalLeftAction

@[reassoc]
theorem double_left (X Y : C) :
    I.map (left a b X Y).hom ≫ b.counit.app (X ⊗ Y) =
      (leftFormula a X (G.obj Y)).inv ≫ X ◁ b.counit.app Y := by
  let := leftAction F
  let := tensoratorLineator F
  let := ModuleLineator.strong (C := C) F
  let := ModuleAdjunction.rightAdjointLinear (C := C) a
  have e : δₗ I X (G.obj Y) = (leftFormula a X (G.obj Y)).inv := by
    apply (cancel_epi (leftFormula a X (G.obj Y)).hom).mp
    rw [Iso.hom_inv_id]
    exact Functor.LeftLinear.μₗ_comp_δₗ I X _
  rw [← e]
  exact ModuleAdjunction.lineator_counit b X Y

@[reassoc]
theorem double_right (X Y : C) :
    I.map (right a b X Y).hom ≫ b.counit.app (X ⊗ Y) =
      (rightFormula a (G.obj X) Y).inv ≫ b.counit.app X ▷ Y :=
  congrArg Quiver.Hom.unmop
    (double_left (reversedAdjunction a) (reversedAdjunction b) (mop Y) (mop X))

include b in
theorem pull_ext {T : C} {c d : G.obj T ⊗ F.obj X ≅ F.obj X ⊗ G.obj T}
    (e : (pull a c).hom ≫ X ◁ b.counit.app T = (pull a d).hom ≫ X ◁ b.counit.app T) :
    c = d := by
  apply Iso.ext
  apply (cancel_mono (left a b X T).hom).mp
  apply (b.homEquiv _ _).symm.injective
  apply (cancel_epi (rightFormula a (G.obj T) X).hom).mp
  simpa only [Adjunction.homEquiv_counit,I.map_comp,assoc,double_left,pull,
    Iso.trans_hom,Iso.symm_hom,CategoryTheory.Functor.mapIso_hom] using e

end CatLib.RelativeModular
