/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:35:15 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Rotation

/-! # Dual support and normalization of the diagonal cup

An entry of the cup can only connect dual simples. On the dual of a
simple the weight equals the positive comparison scalar of its cap.
This is the same scalar that occurs in rotation of channels.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

attribute [local instance] simpleUnit

variable {X Y Z : C}

theorem cup_zero [Simple X] [Simple Y] (n : ¬Nonempty ((Xᘁ : C) ≅ Y)) : cupEntry X Y = 0 := by
  let := simple_rightDual ℂ X
  have z (f : 𝟙_ C ⟶ X ⊗ Y) : f = 0 := by
    let e := (tensorLeftHomLinearEquiv ℂ (𝟙_ C) X (Xᘁ) Y).symm ≪≫ₗ
      Linear.homCongr ℂ (ρ_ (Xᘁ : C)) (Iso.refl Y)
    by_contra h
    let := isIso_of_hom_simple ((map_ne_zero_iff _ e.injective).mpr h)
    exact n ⟨asIso (e f)⟩
  rw [cupEntry,kernel]
  simp only [z,paired_zero,Finset.sum_const_zero,smul_zero]

theorem cup_transport (X : C) (e : Y ≅ Z) (h : IsUnitaryIso e) :
    cupEntry X Y ≫ line X ◁ paired e.hom = cupEntry X Z := by
  have u : IsUnitaryIso (whiskerLeftIso X e) := by
    change dagger (X ◁ e.hom) = X ◁ e.inv
    rw [dagger_whiskerLeft,h]
  rw [cupEntry,cupEntry,root_iso e,Linear.smul_comp,paired_left]
  exact congrArg (_ • ·) (kernel_transport (𝟙_ C) _ u)

theorem cup_pair (V : C) [Simple V] (p : PivotalStructure C)
    (h : pivotalDimension ℂ p V = (fusionFPDim ℂ V : ℂ))
    {c : ℂ} (cap : pivotalCap p V = c • dagger (η_ V (Vᘁ))) :
    c • paired (η_ V (Vᘁ)) = (fusionFPDim ℂ V : ℂ) • kernel (𝟙_ C) (V ⊗ (Vᘁ : C)) := by
  let u := η_ V (Vᘁ)
  have nz : u ≠ 0 := (exactPairing_maps_ne_zero V (Vᘁ : C) (id_nonzero V)).1
  let e := (tensorRightHomLinearEquiv ℂ (𝟙_ C) V (Vᘁ) V).symm ≪≫ₗ
    Linear.homCongr ℂ (λ_ V) (Iso.refl V)
  have one := e.finrank_eq.trans (finrank_endomorphism_simple_eq_one ℂ V)
  have m : c • (u ≫ dagger u) = (fusionFPDim ℂ V : ℂ) • 𝟙 (𝟙_ C) := by
    have a : u ≫ pivotalCap p V = pivotalDimension ℂ p V • 𝟙 _ :=
      quantumDimension_asHom ℂ (p.iso.hom.app V)
    rw [cap,Linear.comp_smul,h] at a
    exact a
  have t (v : 𝟙_ C ⟶ V ⊗ (Vᘁ : C)) :
      c • (v ≫ dagger u ≫ u) = (fusionFPDim ℂ V : ℂ) • v := by
    obtain ⟨r,rfl⟩ := (finrank_eq_one_iff_of_nonzero' u nz).mp one v
    rw [Linear.smul_comp,smul_comm c,← assoc,← Linear.smul_comp,m,
      Linear.smul_comp,id_comp,smul_comm r]
  simpa only [Fintype.sum_unique] using weighted_kernel (fun _ : Unit => u)
    (fun _ => c) (fusionFPDim ℂ V : ℂ) (by simpa only [Fintype.sum_unique] using t)

theorem cup_dual (i : SimpleClass C) (p : PivotalStructure C)
    (h : pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    {c : ℂ} (cap : pivotalCap p i.rep = c • dagger (η_ i.rep (i.repᘁ))) :
    cupEntry i.rep (i.repᘁ : C) = c • paired (η_ i.rep (i.repᘁ)) := by
  have r : rootDim (i.repᘁ : C) = rootDim i.rep := by
    rw [rootDim,rootDim,fusionFPDim_dual_rep]
  rw [cupEntry,r,root_square,cup_pair _ p h cap]

end CatLib.LongoRehren
