/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:29:22 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.Adjoints
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # Compatibility of adjoints with duality in the variable argument -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category TensorFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [RigidCategory C]
  {F : C ⥤ D} [F.Monoidal] {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I)
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def test (T : C) (V : D) : (T ⊗ L.obj V ⟶ 𝟙_ C) ≃ (F.obj T ⊗ V ⟶ 𝟙_ D) :=
  ((leftProjection l T V).symm.homCongr (Iso.refl _)).trans <|
    (l.homEquiv _ _).trans ((Iso.refl _).homCongr (εIso F).symm)

theorem test_apply {T : C} {V : D} (f : T ⊗ L.obj V ⟶ 𝟙_ C) :
    test l T V f = F.obj T ◁ l.unit.app V ≫ μ F T (L.obj V) ≫ F.map f ≫ η F := by
  change 𝟙 _ ≫ (l.unit.app _ ≫ F.map ((leftProjection l T V).hom ≫ f ≫ 𝟙 _)) ≫ η F = _
  rw [id_comp,comp_id,F.map_comp,assoc,assoc (F.map _),unit_leftProjection_assoc]

theorem test_first {S T : C} {V : D} (f : S ⟶ T) (g : T ⊗ L.obj V ⟶ 𝟙_ C) :
    test l _ _ (f ▷ L.obj V ≫ g) = F.map f ▷ V ≫ test l _ _ g := by
  erw [test_apply,test_apply,F.map_comp,assoc,← μ_natural_left_assoc,whisker_exchange_assoc]
  rfl

theorem test_second {T : C} {U V : D} (f : U ⟶ V) (g : T ⊗ L.obj V ⟶ 𝟙_ C) :
    test l _ _ (T ◁ L.map f ≫ g) = F.obj T ◁ f ≫ test l _ _ g := by
  erw [test_apply,test_apply,F.map_comp,assoc,← μ_natural_right_assoc,
    ← whiskerLeft_comp_assoc,← l.unit.naturality,whiskerLeft_comp_assoc]
  rfl

def capEquiv {E : Type*} [Category* E] [MonoidalCategory E] (T X : E) [HasRightDual X] :
    (T ⟶ Xᘁ) ≃ (T ⊗ X ⟶ 𝟙_ E) :=
  ((Iso.refl T).homCongr (λ_ _).symm).trans (tensorRightHomEquiv _ _ _ _).symm

theorem capEquiv_apply {E : Type*} [Category* E] [MonoidalCategory E] {T X : E}
    [HasRightDual X] (f : T ⟶ Xᘁ) :
    capEquiv T X f = f ▷ X ≫ ε_ X (Xᘁ) := by
  apply (tensorRightHomEquiv _ X (Xᘁ) _).injective
  simp only [capEquiv,Equiv.trans_apply,Equiv.apply_symm_apply,Iso.homCongr_apply,
    Iso.refl_inv,id_comp,Iso.symm_hom,tensorRightHomEquiv_whiskerRight_comp_evaluation]

variable [RigidCategory D]

/-- The dual of induction is coinduction of the dual. -/
def flipEquiv (T : C) (V : D) : (T ⟶ I.obj (Vᘁ)) ≃ (T ⟶ (L.obj V)ᘁ) :=
  (a.homEquiv _ _).symm.trans <| (capEquiv _ V).trans <|
    (test l T V).symm.trans (capEquiv _ _).symm

theorem flip_spec {T : C} {V : D} (f : T ⟶ I.obj (Vᘁ)) :
    test l T V (flipEquiv l a T V f ▷ L.obj V ≫ ε_ (L.obj V) ((L.obj V)ᘁ)) =
      (F.map f ≫ a.counit.app (Vᘁ)) ▷ V ≫ ε_ V (Vᘁ) := by
  rw [← capEquiv_apply]
  simp only [flipEquiv,Equiv.trans_apply,Equiv.apply_symm_apply,capEquiv_apply,
    Adjunction.homEquiv_counit]

def flipMap (V : D) : I.obj (Vᘁ) ⟶ (L.obj V)ᘁ := flipEquiv l a _ V (𝟙 _)

theorem flip_eval (V : D) :
    test l _ _ (flipMap l a V ▷ L.obj V ≫ ε_ (L.obj V) ((L.obj V)ᘁ)) =
      a.counit.app (Vᘁ) ▷ V ≫ ε_ V (Vᘁ) := by
  rw [flipMap,flip_spec,F.map_id,id_comp]

instance flipMap_isIso (V : D) : IsIso (flipMap l a V) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  suffices (fun f : T ⟶ _ => f ≫ flipMap l a V) = ⇑(flipEquiv l a T V) by
    rw [this]
    exact (flipEquiv l a T V).bijective
  funext f
  apply (capEquiv T (L.obj V)).injective
  apply (test l T V).injective
  rw [capEquiv_apply,capEquiv_apply,flip_spec,comp_whiskerRight,assoc,test_first,flip_eval,
    comp_whiskerRight,assoc]

@[reassoc]
theorem flip_natural {U V : D} (f : U ⟶ V) :
    I.map (fᘁ) ≫ flipMap l a U = flipMap l a V ≫ (L.map f)ᘁ := by
  apply (capEquiv _ (L.obj U)).injective
  apply (test l _ U).injective
  rw [capEquiv_apply,capEquiv_apply,comp_whiskerRight,assoc,test_first,flip_eval,
    comp_whiskerRight,assoc,rightAdjointMate_comp_evaluation,← whisker_exchange_assoc,
    test_second,flip_eval]
  erw [← comp_whiskerRight_assoc,a.counit.naturality,comp_whiskerRight,assoc,
    rightAdjointMate_comp_evaluation,whisker_exchange_assoc]
  rfl

end CatLib.RelativeModular
