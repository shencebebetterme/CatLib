/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:29:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.PositiveActionOnClasses

/-! # Multiplication of the two section functors -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] (M : PicardModule k C)
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ
local notation "R" => M.morita.dual.equiv.functor
local notation "I" => positiveInduction k C M.carrier
local notation "J" => centerAction C M.carrier k
local notation "DC" => DualModuleCategory C M.carrier k
local notation "V" => Center.forget (DC)
local notation "L" => (J) ⋙ V
local notation "B" => (O) ⋙ U ⋙ R

def ev {A D : DualModuleCategory C M.carrier k} (f : A ⟶ D) (m : M.carrier) :
    A.unmop.obj.toFunctor.obj m ⟶ D.unmop.obj.toFunctor.obj m :=
  f.unmop.hom.hom.app m

theorem ev_left (Z W : Center C) (m : M.carrier) :
    ev M (μ (L) Z W) m = (αₗ Z.1 W.1 m).inv := by
  change 𝟙 _ ≫ (αₗ Z.1 W.1 m).inv = _
  simp

theorem ev_positive (X Y : C) (m : M.carrier) :
    ev M (μ (I) X Y) m = (αₗ X Y m).inv := by
  change ev M (μ (L) ((P).obj X) ((P).obj Y)) m ≫ (𝟙 (X ⊗ Y)) ⊵ₗ m = _
  erw [ev_left,id_actionHomLeft,Category.comp_id]
  rfl

theorem inverse_μ (X Y : C) :
    let E := mopEquiv C
    letI : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
    letI := E.inverseMonoidal
    μ E.inverse (mop X) (mop Y) = (β_ X Y).hom := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  have h : NatTrans.IsMonoidal E.unitIso.hom := inferInstance
  have q := h.tensor X Y
  change 𝟙 _ ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 Y) ≫ μ E.inverse (mop X) (mop Y) ≫
    (𝟙 _ ≫ (μ (O) ((P).obj X) ((P).obj Y)).f.unmop ≫ 𝟙 _) at q
  rw [Category.id_comp,id_tensorHom_id,Category.id_comp,Category.id_comp,
    Category.comp_id,CenterOpposite.μ_unmop] at q
  exact (Iso.eq_comp_inv (β_ X Y)).mp q |>.symm.trans (by simp)


theorem ev_right (Z W : Center C) (m : M.carrier) :
    ev M (μ (B) Z W) m =
      (αₗ Z.1 W.1 m).inv ≫ (β_ Z.1 W.1).hom ⊵ₗ m ≫ (β_ Z W).inv.f ⊵ₗ m := by
  let E := mopEquiv C
  let : E.functor.Monoidal := (inferInstance : (sectionRight C).Monoidal)
  let := E.inverseMonoidal
  change ((ev M (μ (I) Z.1 W.1) m ≫ (μ E.inverse (mop Z.1) (mop W.1)) ⊵ₗ m) ≫
    (𝟙 (W.1 ⊗ Z.1) ⊵ₗ m)) ≫ (μ (O) Z W).f.unmop ⊵ₗ m = _
  erw [ev_positive, inverse_μ, id_actionHomLeft, Category.comp_id, Category.assoc,
    CenterOpposite.μ_unmop,show (β_ Z W).inv.f = (Z.2.β W.1).inv from IsIso.Iso.inv_hom _]

end CatLib.SectionTransport
