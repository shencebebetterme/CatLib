/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:17:12 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Local.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # The braided equivalence and the local forgetful functor -/

@[expose] public section
noncomputable section
namespace CatLib.CentralLocal
open CategoryTheory Category MonoidalCategory Limits MonoidalEM TensorFunctor
variable {C : Type*} [Category* C] [MonoidalCategory C] [HasReflexiveCoequalizers C]
    [Polyad.TensorExact C] {M : C} [MonObj M] [CentralMonObj M]
    [IsMonoidalMonad (rightModuleMonad M)] [InvertibleStrength (rightModuleMonad M)]
local notation "T" => rightModuleMonad M
local notation "σ" => CentralMonObj.crossing M
attribute [local instance] exact_monad monoidal free MonoidalEM.forget adjunction projection left_iso right_iso
set_option maxHeartbeats 500000
variable [Canonical M]
local notation "L" => liftAlgebra M
open CategoryTheory.Monoidal Functor.LaxMonoidal
variable (M)
local notation "E" => equivalenceTransported (equivalence M)
set_option quotPrecheck false
local notation "Z" => RelativeCenter.induced (T).adj
set_option backward.isDefEq.respectTransparency false

/-- Use the balanced product supplied by the equivalence. -/
abbrev Local := Transported (equivalence M)

def forgetLocal : Local M ⥤ Center C :=
  (IsLocalModule (L)).ι ⋙ (rightModuleMonad (L)).forget

def forgetIso : forgetLocal M ≅ (E).inverse ⋙ (Z) :=
  ((E).invFunIdAssoc (forgetLocal M)).symm

@[instance_reducible, local instance] def lax : (forgetLocal M).LaxMonoidal :=
  pullLax (forgetIso M)

theorem iso_monoidal : (forgetIso M).hom.IsMonoidal := pull_monoidal (forgetIso M)

attribute [local instance] iso_monoidal

@[instance_reducible] def laxBraided : (forgetLocal M).LaxBraided :=
  by
    let : (forgetIso M).symm.hom.IsMonoidal := inferInstanceAs (forgetIso M).inv.IsMonoidal
    exact Functor.LaxBraided.ofNatIso (forgetIso M).symm

/-- The comparison is braided in both directions. -/
def braided_equivalence : (E).functor.Braided × (E).inverse.Braided :=
  ⟨inferInstance,inferInstance⟩

def comparisonIso : (E).functor ⋙ forgetLocal M ≅ (Z) :=
  Functor.isoWhiskerLeft (E).functor (forgetIso M) ≪≫ (E).funInvIdAssoc (Z)

theorem comparison_monoidal : (comparisonIso M).hom.IsMonoidal := by
  have : ((E).funInvIdAssoc (Z)).hom.IsMonoidal := by
    unfold Equivalence.funInvIdAssoc
    let : (E).unitIso.hom.IsMonoidal := inferInstanceAs (E).unit.IsMonoidal
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom]
    infer_instance
  unfold comparisonIso
  rw [Iso.trans_hom,Functor.isoWhiskerLeft_hom]
  infer_instance

theorem comparison_identity (A : Center (RightModules M)) :
    (comparisonIso M).hom.app A = 𝟙 ((Z).obj A) := by
  change (forgetIso M).hom.app ((E).functor.obj A) ≫ ((E).funInvIdAssoc (Z)).hom.app A = _
  rw [Equivalence.funInvIdAssoc_hom_app]
  change ((E).invFunIdAssoc (forgetLocal M)).inv.app _ ≫ _ = _
  rw [Equivalence.invFunIdAssoc_inv_app,Equivalence.counitInv_app_functor]
  change (Z).map _ ≫ (Z).map _ = _
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,CategoryTheory.Functor.map_id]
  rfl

end CatLib.CentralLocal
