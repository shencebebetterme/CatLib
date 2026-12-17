/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:14:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraTensor

/-! # Invertible bimodules act on module categories

Right modules over an internal algebra are precisely the bimodules whose
left algebra is the tensor unit. This identifies tensoring by an invertible
bimodule with an equivalence of right module categories (EGNO, §7.8).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace RightModules
variable (A : Mon C)

/-- Equip a right module with the canonical left action by the unit. -/
def toUnitBimod : RightModules A.X ⥤ Bimod (Mon.trivial C) A where
  obj M := {
    X := M.A
    actLeft := (λ_ M.A).hom
    one_actLeft := by change 𝟙 _ ▷ _ ≫ _ = _; simp
    left_assoc := by change (λ_ _).hom ▷ _ ≫ _ = _; monoidal
    actRight := M.a
    actRight_one := M.action.unit
    right_assoc := M.action.assoc
    middle_assoc := by
      change (λ_ M.A).hom ▷ A.X ≫ M.a = (α_ _ _ _).hom ≫ (𝟙_ C) ◁ M.a ≫ _
      simp }
  map f := {
    hom := f.f
    left_act_hom := (leftUnitor_naturality f.f).symm
    right_act_hom := (hom_comm _ f).symm }

/-- Forget the canonical unit action of a bimodule. -/
def ofUnitBimod : Bimod (Mon.trivial C) A ⥤ RightModules A.X where
  obj P := ofAction { act := P.actRight, unit := P.actRight_one, assoc := P.right_assoc }
  map f := { f := f.hom, h := f.right_act_hom.symm }

theorem unitBimod_actLeft (P : Bimod (Mon.trivial C) A) : P.actLeft = (λ_ P.X).hom := by
  have h := P.one_actLeft
  change 𝟙 (𝟙_ C) ▷ P.X ≫ P.actLeft = _ at h
  simpa using h

/-- The category of right modules as the hom category from the unit algebra. -/
def unitBimodEquivalence : RightModules A.X ≌ Bimod (Mon.trivial C) A :=
  CategoryTheory.Equivalence.mk (toUnitBimod A) (ofUnitBimod A)
    (NatIso.ofComponents (fun M => Monad.Algebra.isoMk (Iso.refl M.A) (by simp [toUnitBimod, ofUnitBimod, ofAction]))
      (by intros; ext; simp [toUnitBimod, ofUnitBimod]))
    (NatIso.ofComponents (fun P => Bimod.isoOfIso (Iso.refl P.X)
      (by change (λ_ P.X).hom ≫ 𝟙 _ = (𝟙_ C) ◁ 𝟙 _ ≫ P.actLeft
          simp [unitBimod_actLeft A P])
      (by simp [toUnitBimod, ofUnitBimod, ofAction]))
      (by intro X Y f; ext; exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))

end RightModules

section Bicategory
open Bicategory
variable {B : Type*} [Bicategory B] {a b : B}

/-- Postcomposition by mutually inverse 1-morphisms is an equivalence on
every representable hom category of a bicategory. -/
def postcompEquivalence (d : B) (p : a ⟶ b) (q : b ⟶ a)
    (u : p ≫ q ≅ 𝟙 a) (v : q ≫ p ≅ 𝟙 b) : (d ⟶ a) ≌ (d ⟶ b) :=
  CategoryTheory.Equivalence.mk (postcomp d p) (postcomp d q)
    ((associatorNatIsoLeft d p q ≪≫ (postcomposing d a a).mapIso u ≪≫ rightUnitorNatIso d a).symm)
    (associatorNatIsoLeft d q p ≪≫ (postcomposing d b b).mapIso v ≪≫ rightUnitorNatIso d b)
end Bicategory

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
attribute [local instance] Bimod.monBicategory

/-- An invertible internal bimodule induces an equivalence on right modules,
implemented by relative tensor product with the two bimodules. -/
def rightModulesEquivalenceOfBimodules {A B : Mon C} (P : Bimod A B) (Q : Bimod B A)
    (u : P.tensorBimod Q ≅ Bimod.regular A) (v : Q.tensorBimod P ≅ Bimod.regular B) :
    RightModules A.X ≌ RightModules B.X :=
  (RightModules.unitBimodEquivalence A).trans
    ((postcompEquivalence (Mon.trivial C) P Q u v).trans (RightModules.unitBimodEquivalence B).symm)

end CatLib
