/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:17:44 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Algebra
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.Models.WZW.SymplecticFour.Local

/-! # The exceptional module category and its local subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096

abbrev IX := RightModules A₁.X
abbrev Local := LocalModules A₁.X

theorem comm : IsCommMonObj A₁.X := etale.1.1
@[instance_reducible] def ixFusion : FusionCategory ℂ IX :=
  RightModules.fusion ℂ A₁.X etale
@[instance_reducible] def localFusion : BraidedFusionCategory ℂ Local :=
  LocalModules.braidedFusion ℂ A₁.X etale
attribute [local instance] comm ixFusion localFusion
@[instance_reducible] def ixRigid : RigidCategory IX := ixFusion.rigid
@[instance_reducible] def localRigid : RigidCategory Local := localFusion.rigid
attribute [local instance] ixRigid localRigid

theorem nd : IsMugerNondegenerate S := (quantumModel .G₂ 3).nondegenerate

theorem ix_dim : fusionGlobalFPDim (C:=IX) ℂ = 3+δ^2 := by
  have h := RightModules.globalFPDim ℂ A₁.X etale
  rw [global,algebra_dim] at h
  rw [h,div_eq_iff (by unfold δ; positivity : 2+δ ≠ 0),quadratic]
  ring

theorem local_dim : fusionGlobalFPDim (C:=Local) ℂ = 3 := by
  have h := LocalModules.globalFPDim ℂ A₁.X etale nd
  rw [global,algebra_dim] at h
  exact h.trans (mul_div_cancel_right₀ _ (by unfold δ; positivity))

theorem local_pointed : IsPointedTensorCategory (C:=Local) := by
  let _ := SimpleClass.fintype ℂ Local
  exact FusionGrading.pointed_of_prime_globalFPDim (by decide : Nat.Prime 3)
    (by simpa using local_dim)

abbrev free := Monad.free (rightModuleMonad A₁.X)
abbrev X : IX := free.obj (line 1)

theorem X_dim : fusionFPDim ℂ X = δ := by
  let _ := SimpleClass.fintype ℂ S
  let _ := SimpleClass.fintype ℂ IX
  exact (fusionFPDim_map ℂ free (RightModules.freeTensoratorIso A₁.X)
    (RightModules.freeTensorUnitIso A₁.X) (line 1)).trans (fp 1)

theorem X_simple : Simple X := by
  apply (IsMultifusionCategory.semisimple (k:=ℂ) X).simple_of_end_finrank_one ℂ
  refine (LinearAdjunction.homEquiv ℂ (rightModuleMonad A₁.X).adj (line 1) X).finrank_eq.symm.trans ?_
  let Y := line 1
  change Module.finrank ℂ (Y ⟶ Y ⊗ ((𝟙_ S) ⊞ J)) = 1
  let r := (biprod.fst : ((𝟙_ S) ⊞ J) ⟶ 𝟙_ S)
  let i := (biprod.inl : 𝟙_ S ⟶ ((𝟙_ S) ⊞ J))
  let u := (ρ_ Y).inv ≫ Y ◁ i
  let v := Y ◁ r ≫ (ρ_ Y).hom
  have e : u ≫ v = 𝟙 Y := by
    simp only [u,v,i,r,assoc,←whiskerLeft_comp_assoc,biprod.inl_fst,whiskerLeft_id,
      id_comp,Iso.inv_hom_id]
  have nz : u ≠ 0 := fun z => id_nonzero Y (by rw [←e,z,zero_comp])
  apply (finrank_eq_one_iff_of_nonzero' u nz).mpr
  intro f
  have m : Module.finrank ℂ (Y ⟶ Y ⊗ J) = 0 := (count 1 5 1).trans (by decide +kernel)
  have zero : f ≫ Y ◁ (biprod.snd : ((𝟙_ S) ⊞ J) ⟶ J) = 0 := by
    by_contra n
    exact m.not_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,n⟩)
  obtain ⟨a,h⟩ := (finrank_eq_one_iff_of_nonzero' _ (id_nonzero Y)).mp
    (finrank_endomorphism_simple_eq_one ℂ Y) (f ≫ v)
  refine ⟨a,?_⟩
  have tot : v ≫ u + (Y ◁ biprod.snd) ≫ Y ◁ biprod.inr = 𝟙 (Y ⊗ ((𝟙_ S) ⊞ J)) := by
    simp only [v,u,r,i,assoc,Iso.hom_inv_id_assoc,←whiskerLeft_comp,←MonoidalPreadditive.whiskerLeft_add,
      biprod.total,whiskerLeft_id]
  have t := congrArg (f ≫ ·) tot
  rw [Preadditive.comp_add,←assoc f v,←assoc f (Y ◁ biprod.snd),←h,zero,zero_comp,add_zero,comp_id,
    Linear.smul_comp,id_comp] at t
  exact t

end CatLib.WZW.ExceptionalThree
