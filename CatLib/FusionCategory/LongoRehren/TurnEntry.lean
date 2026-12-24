/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:36:02 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.DualCup

/-! # Frobenius rotation of a multiplication entry

A cup followed by multiplication on the first two factors gives the
corresponding comultiplication entry. The two square roots in the
vertex weights compensate for the dimension ratio in rotation.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory FusionCenter MonoidalLinear MonoidalPreadditive Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

def turnEntry (A S V Y : C) [Simple S] : line A ⟶ line S ⊗ line Y :=
  (ρ_ (line A)).inv ≫ line A ◁ cupEntry V Y ≫
    (α_ (line A) (line V) (line Y)).inv ≫ dagger (split S A V) ▷ line Y

variable {A S V Y Z : C} [Simple S]

theorem turn_transport (A S V : C) [Simple S] (e : Y ≅ Z) (h : IsUnitaryIso e) :
    turnEntry A S V Y ≫ line S ◁ paired e.hom = turnEntry A S V Z := by
  rw [turnEntry,turnEntry,← cup_transport _ e h,whiskerLeft_comp,assoc,assoc,assoc,
    ← whisker_exchange,assoc,associator_inv_naturality_right_assoc]

theorem split_transport (A S : C) [Simple A] (e : Y ≅ Z) (h : IsUnitaryIso e) :
    split A S Y ≫ line S ◁ paired e.hom = split A S Z := by
  rw [split,split,weight,weight,root_iso e,Linear.smul_comp,paired_left]
  have u : IsUnitaryIso (whiskerLeftIso S e) := by
    change dagger (S ◁ e.hom) = S ◁ e.inv
    rw [dagger_whiskerLeft,h]
  exact congrArg (_ • ·) (kernel_transport A _ u)

theorem turn_zero [Simple V] [Simple Y] (n : ¬Nonempty ((Vᘁ : C) ≅ Y)) :
    turnEntry A S V Y = 0 := by
  rw [turnEntry,cup_zero n,whiskerLeft_zero,zero_comp,comp_zero]

theorem turn_expand_entry (A S : C) [Simple S] (i : SimpleClass C) {c : ℂ}
    (cup : cupEntry i.rep (i.repᘁ : C) = c • paired (η_ i.rep (i.repᘁ))) :
    turnEntry A S i.rep (i.repᘁ : C) = weight S A i.rep •
      (c • ∑ a, paired (turn (vertex S (A ⊗ i.rep) a))) := by
  rw [turnEntry,cup,split_dagger,kernel_dagger]
  simp only [whiskerLeft_smul,smul_whiskerRight,sum_whiskerRight,Linear.smul_comp,
    Linear.comp_smul,Preadditive.comp_sum,smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [paired_unit_right_inv,paired_left,paired_right,paired_assoc_inv,paired_comp,turn_apply]

theorem turn_weight (A S : C) [Simple A] [Simple S] (i : SimpleClass C) :
    weight S A i.rep * ((fusionFPDim ℂ S : ℂ) / fusionFPDim ℂ A) =
      weight A S (i.repᘁ : C) := by
  have d : rootDim (i.repᘁ : C) = rootDim i.rep := by
    rw [rootDim,rootDim,fusionFPDim_dual_rep]
  rw [weight,weight,d,← root_square S,← root_square A]
  have a := root_ne A
  have b := root_ne S
  field_simp

variable [Simple A] (p : PivotalStructure C)
    (a : pivotalDimension ℂ p A = (fusionFPDim ℂ A : ℂ))
    (s : pivotalDimension ℂ p S = (fusionFPDim ℂ S : ℂ))
include a s

theorem turn_exact (i : SimpleClass C)
    (h : pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) :
    turnEntry A S i.rep (i.repᘁ : C) = split A S (i.repᘁ : C) := by
  obtain ⟨c,_,cap⟩ := Unitary.pivotalCap_eq_dagger p (fp_positive _) h
  rw [turn_expand_entry A S i (cup_dual i p h cap),turn_kernel p a s cap,
    smul_smul,turn_weight,split]

theorem turn_iso (i : SimpleClass C)
    (h : pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) (e : (i.repᘁ : C) ≅ Y) :
    turnEntry A S i.rep Y = split A S Y := by
  rw [← turn_transport _ _ _ (phase e) (phase_unitary e),turn_exact p a s i h,
    split_transport _ _ _ (phase_unitary e)]

end CatLib.LongoRehren
