/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:38:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.TwistNaturality
public import CatLib.TensorCategory.Module.ActionEnd.SymmetricForms
public import CatLib.TensorCategory.RelativeModular.Projection

/-! # The second right adjoint at a general tensor parameter -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable {k : Type v} [Field k] {C M : Type*} [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [IsAlgClosed k]
    (ex : IsExactModuleAction C M)
local notation "R" => RightExactLinearFunctor k M M
local notation "A" => action k C M
local notation "U" => right k C M

local notation "N" => nakayama (k := k) ex
variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (j : 𝟭 M ≅ Serre.relative h ex)

/-- Identify the second right adjoint on double duals. The endofunctor
on the right sends m to X acting on the Nakayama functor at m. -/
def secondComparison :
    doubleDual C ⋙ second k C M ex ≅ action k C M ⋙ tensorRight N :=
  Functor.isoWhiskerLeft (doubleDual C)
      (RelativeModular.rightTensor (adj k C M) (secondAdj k C M ex)).symm ≪≫
    (Functor.associator ..).symm ≪≫
    Functor.isoWhiskerRight (Serre.untwistAction h ex j) (tensorRight N)

/-- Theorem 6.9 for arbitrary X. -/
def formsWith (F : R) (X : C) :
    ((U).obj F ⟶ (doubleDual C).obj X) ≃ₗ[k] (F ⟶ (A).obj X ⊗ N) :=
  (LinearAdjunction.homEquiv k (secondAdj k C M ex) F _).symm.trans
    (Linear.homCongr k (Iso.refl _) ((secondComparison ex h j).app X))

theorem formsWith_left {F G : R} {X : C} (f : F ⟶ G)
    (g : (U).obj G ⟶ (doubleDual C).obj X) :
    formsWith ex h j F X ((U).map f ≫ g) = f ≫ formsWith ex h j G X g := by
  let a := secondAdj k C M ex
  let i := secondComparison ex h j
  change (𝟙 _ ≫ a.homEquiv F _ ((U).map f ≫ g)) ≫ i.hom.app X =
    f ≫ (𝟙 _ ≫ a.homEquiv G _ g) ≫ i.hom.app X
  rw [id_comp,id_comp,a.homEquiv_naturality_left,assoc]

theorem formsWith_right {F : R} {X Y : C} (f : X ⟶ Y)
    (g : (U).obj F ⟶ (doubleDual C).obj X) :
    formsWith ex h j F Y (g ≫ (doubleDual C).map f) =
      formsWith ex h j F X g ≫ (A).map f ▷ N := by
  let a := secondAdj k C M ex
  let i := secondComparison ex h j
  have w : (second k C M ex).map ((doubleDual C).map f) ≫ i.hom.app Y =
      i.hom.app X ≫ (A).map f ▷ N := i.hom.naturality f
  change (𝟙 _ ≫ a.homEquiv F _ (g ≫ (doubleDual C).map f)) ≫ i.hom.app Y =
    ((𝟙 _ ≫ a.homEquiv F _ g) ≫ i.hom.app X) ≫ _
  rw [id_comp,id_comp,a.homEquiv_naturality_right,assoc,w,assoc]

attribute [local instance] ProjectiveEvaluation.abelian
open Abelian
universe w z
variable [HasExt.{w} C] [HasExt.{z} (RightExactLinearFunctor k M M)]

/-- Theorem 7.4. The Ext adjunction composed with the natural comparison. -/
def extWith (F : R) (X : C) (n : ℕ) :
    Ext.{w} ((U).obj F) ((doubleDual C).obj X) n ≃ₗ[k]
      Ext.{z} F ((A).obj X ⊗ N) n :=
  (extRight k C M ex F _ n).trans
    (extTarget k ((secondComparison ex h j).app X) n)

theorem extWith_left {F G : R} {X : C} {n : ℕ} (f : F ⟶ G)
    (g : Ext.{w} ((U).obj G) ((doubleDual C).obj X) n) :
    extWith ex h j F X n ((Ext.mk₀ ((U).map f)).comp g (zero_add n)) =
      (Ext.mk₀ f).comp (extWith ex h j G X n g) (zero_add n) := by
  let := (adj k C M).isRightAdjoint
  let := right_colimits k C M ex
  obtain ⟨_,_⟩ := second_exact k C M ex
  let a := secondAdj k C M ex
  let i := Ext.mk₀ ((secondComparison ex h j).hom.app X)
  change (a.extEquiv ((Ext.mk₀ ((U).map f)).comp g (zero_add n))).comp i (add_zero n) =
    (Ext.mk₀ f).comp ((a.extEquiv g).comp i (add_zero n)) (zero_add n)
  rw [a.extEquiv_naturality_left₀]
  exact Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by simp)

theorem extWith_right {F : R} {X Y : C} {n : ℕ} (f : X ⟶ Y)
    (g : Ext.{w} ((U).obj F) ((doubleDual C).obj X) n) :
    extWith ex h j F Y n (g.comp (Ext.mk₀ ((doubleDual C).map f)) (add_zero n)) =
      (extWith ex h j F X n g).comp (Ext.mk₀ ((A).map f ▷ N)) (add_zero n) := by
  let := (adj k C M).isRightAdjoint
  let := right_colimits k C M ex
  obtain ⟨_,_⟩ := second_exact k C M ex
  let a := secondAdj k C M ex
  let i := secondComparison ex h j
  have w : (second k C M ex).map ((doubleDual C).map f) ≫ i.hom.app Y =
      i.hom.app X ≫ (A).map f ▷ N := i.hom.naturality f
  change (a.extEquiv (g.comp (Ext.mk₀ ((doubleDual C).map f)) (add_zero n))).comp
    (Ext.mk₀ (i.hom.app Y)) (add_zero n) =
    ((a.extEquiv g).comp (Ext.mk₀ (i.hom.app X)) (add_zero n)).comp _ _
  rw [a.extEquiv_naturality_right₀,Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero,Ext.mk₀_comp_mk₀,w]

end CatLib.ActionEnd
