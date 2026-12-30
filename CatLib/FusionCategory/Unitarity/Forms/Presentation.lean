/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:14:20 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Positivity
public import CatLib.FusionCategory.Unitarity.Forms.Extension
public import CatLib.FusionCategory.ObjectPresentation
public import CatLib.FusionCategory.Unitarity.Lifting.CStarOfPositive
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge

/-! # A unitary presentation from a finite calibration

Equip the simple representatives with forms such that the unit and
each simple tensor product have resolutions by these forms. Arbitrary
admissible forms then give a category with a positive monoidal dagger.
The C*-norm is the one induced by this dagger.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory MonoidalCategory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {D : ContravariantTensor C}

/-- The compatibility tests on the tensor unit and the simple representatives. -/
structure Calibration (D : ContravariantTensor C) where
  forms : D.SimpleForms
  unit : D.Admissible forms D.one
  preserves (i : SimpleClass C) : D.Preserves forms (forms i)

namespace Calibration

variable (K : D.Calibration)

/-- Objects of the presentation carry an admissible form. The dagger
does not require any additional choice of bases on the duals. -/
def presentation : ObjectPresentation ℂ C where
  Label X := {p : D.Form X // D.Admissible K.forms p}
  choose X := Classical.indefiniteDescription _ (D.exists_admissible K.forms X)
  unit := ⟨D.one,K.unit⟩
  tensor p q := ⟨D.tensor p.val q.val,tensor_admissible K.preserves p.property q.property⟩
  right _ := Classical.indefiniteDescription _ (D.exists_admissible K.forms _)
  left _ := Classical.indefiniteDescription _ (D.exists_admissible K.forms _)

abbrev Obj := K.presentation.Obj

abbrev forget : K.Obj ⥤ C := K.presentation.eval

abbrev equivalence : K.Obj ≌ C := K.presentation.equivalence

/-- The chosen form on an object. -/
abbrev form (X : K.Obj) : D.Form (K.forget.obj X) := (K.presentation.label X).val

theorem admissible (X : K.Obj) : D.Admissible K.forms (K.form X) :=
  (K.presentation.label X).property

instance daggerCategory : DaggerCategory K.Obj where
  dagger {X Y} f := InducedCategory.homMk (D.adj (K.form X) (K.form Y) f.hom)
  dagger_id X := InducedCategory.hom_ext (D.adj_id (K.form X))
  dagger_comp {X Y Z} f g := InducedCategory.hom_ext
    (D.adj_comp (K.form X) (K.form Y) (K.form Z) f.hom g.hom)
  dagger_dagger {X Y} f := InducedCategory.hom_ext
    ((K.admissible X).involutive (K.admissible Y) f.hom)

instance daggerLinear : DaggerLinear K.Obj where
  add {X Y} f g := InducedCategory.hom_ext (D.adj_add (K.form X) (K.form Y) f.hom g.hom)
  smul {X Y} z f := InducedCategory.hom_ext (D.adj_smul (K.form X) (K.form Y) z f.hom)

instance proper : IsProperDagger K.Obj where
  eq_zero_of_dagger_comp_self {X Y} f h := InducedCategory.hom_ext
    ((K.admissible X).proper (K.admissible Y) f.hom (congrArg K.forget.map h))

theorem positive : IsPositiveDagger K.Obj := by
  intro X Y f c ne h
  exact (K.admissible X).positive (K.admissible Y) f.hom c
    (fun hz => ne (InducedCategory.hom_ext hz)) (congrArg K.forget.map h)

instance unitaryMonoidal : UnitaryMonoidalCategory K.Obj where
  tensor_dagger {X₁ Y₁ X₂ Y₂} f g := InducedCategory.hom_ext
    (D.adj_tensor (K.form X₁) (K.form Y₁) (K.form X₂) (K.form Y₂) f.hom g.hom)
  associator_unitary X Y Z := InducedCategory.hom_ext
    (D.adj_associator (K.form X) (K.form Y) (K.form Z))
  leftUnitor_unitary X := InducedCategory.hom_ext (D.adj_leftUnitor (K.form X))
  rightUnitor_unitary X := InducedCategory.hom_ext (D.adj_rightUnitor (K.form X))

/-- The calibrated dagger admits complete C*-norms on morphism spaces. -/
instance unitaryFusion : UnitaryFusionCategory K.Obj := by
  let := AdmitsFusion.ofExisting ℂ K.Obj
  let := isUnitaryFusion_of_isPositiveDagger K.positive
  let := IsUnitaryFusion.admitsCStarNorm K.Obj
  let := AdmitsCStarNorm.toCStarCategory K.Obj
  exact UnitaryFusionCategory.ofExisting K.Obj

end Calibration
end CatLib.ContravariantTensor
