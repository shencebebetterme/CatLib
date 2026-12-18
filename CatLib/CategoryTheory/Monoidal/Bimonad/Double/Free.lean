/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:47:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Inverse
public import CatLib.TensorCategory.Center.RelativeRigidUnit

/-! # The free relative central object -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]
namespace Relative
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal]
variable (P : Relative U) [RightRigidCategory C] [LeftRigidCategory D]

omit [RightRigidCategory C] [LeftRigidCategory D] in
@[reassoc]
theorem unit_natural {X Y : C} (f : X ⟶ Y) : P.unit X ≫ P.map f = f ≫ P.unit Y := by
  rw [unit,unit,assoc,assoc,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    P.natural_assoc,whisker_exchange_assoc,rightUnitor_inv_naturality_assoc]

omit [LeftRigidCategory D] in
theorem map_crossing {X Y : C} (f : X ⟶ Y) (B : D) :
    P.map f ▷ U.obj B ≫ P.crossing Y B = P.crossing X B ≫ U.obj B ◁ P.map f := by
  apply P.tensor_ext X
  intro A
  rw [whiskerLeft_comp,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,P.natural,comp_whiskerRight,assoc,P.cross,
    P.cross_assoc]
  unfold l
  rw [assoc,← associator_naturality_right,← whisker_exchange_assoc,
    P.natural_assoc]
  simp only [r,assoc,whisker_exchange_assoc]
  monoidal

def free : C ⥤ RelativeCenter U where
  obj X := ⟨(P X).obj,P.half X⟩
  map f := ⟨P.map f,P.map_crossing f⟩
  map_id X := RelativeCenter.Hom.ext (P.map_id X)
  map_comp f g := RelativeCenter.Hom.ext (P.map_comp f g)

variable {X : C} (V : RelativeCenter U)

def family : Family (U ⋙ tensorLeft V.1) U V.1 where
  app A := (V.2.β A).hom
  naturality _ _ f := V.2.naturality f

def counit : (P V.1).obj ⟶ V.1 := (P V.1).desc (family V)

omit [RightRigidCategory C] [LeftRigidCategory D] in
@[reassoc]
theorem counit_spec (A : D) :
    (P V.1).part.app A ≫ U.obj A ◁ P.counit V = (V.2.β A).hom := (P V.1).fac _ A

omit [RightRigidCategory C] [LeftRigidCategory D] in
theorem beta_tensor (A B : D) :
    r U V.1 A B ≫ (V.2.β (A ⊗ B)).hom ≫ l U A B V.1 =
      (V.2.β A).hom ▷ U.obj B ≫ (α_ _ _ _).hom ≫ U.obj A ◁ (V.2.β B).hom := by
  rw [r,l,assoc,← assoc _ (V.2.β _).hom,← μIso_hom,V.2.monoidal]
  simp only [μIso_hom,assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,μ_δ,
    id_whiskerRight,id_comp,Iso.inv_hom_id,comp_id]

omit [LeftRigidCategory D] in
theorem counit_crossing (B : D) :
    P.counit V ▷ U.obj B ≫ (V.2.β B).hom = P.crossing V.1 B ≫ U.obj B ◁ P.counit V := by
  apply P.tensor_ext V.1
  intro A
  rw [whiskerLeft_comp,whiskerLeft_comp,← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc,P.counit_spec,P.cross_assoc]
  unfold l
  rw [assoc,
    ← associator_naturality_right,← whisker_exchange_assoc,P.counit_spec_assoc]
  exact (beta_tensor V A B).symm

omit [RightRigidCategory C] [LeftRigidCategory D] in
theorem unit_counit : P.unit V.1 ≫ P.counit V = 𝟙 _ := by
  rw [unit,assoc,assoc,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    P.counit_spec_assoc,← assoc (V.2.β _).hom,V.2.unit]
  simp [← whiskerLeft_comp_assoc]

@[reassoc]
theorem map_counit (X : C) : P.map (P.unit X) ≫ P.counit (P.free.obj X) = 𝟙 _ := by
  apply (P X).hom_ext
  intro A
  erw [whiskerLeft_comp,P.natural_assoc,P.counit_spec (P.free.obj X) A]
  change P.unit X ▷ U.obj A ≫ P.crossing X A = _
  rw [P.unit_crossing]
  simp

omit [RightRigidCategory C] [LeftRigidCategory D] in
theorem counit_natural {V W : RelativeCenter U} (f : V ⟶ W) :
    P.map f.f ≫ P.counit W = P.counit V ≫ f.f := by
  apply (P V.1).hom_ext
  intro A
  rw [whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,P.counit_spec,P.counit_spec_assoc,f.comm]

def adjunction : P.free ⊣ RelativeCenter.forget U where
  unit :=
    { app := P.unit
      naturality _ _ f := (P.unit_natural f).symm }
  counit :=
    { app V := ⟨P.counit V,P.counit_crossing V⟩
      naturality _ _ f := RelativeCenter.Hom.ext (P.counit_natural f) }
  left_triangle_components X := RelativeCenter.Hom.ext (P.map_counit X)
  right_triangle_components := P.unit_counit

end Relative
end CatLib.HopfDouble
