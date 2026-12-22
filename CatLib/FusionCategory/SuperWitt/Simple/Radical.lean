/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:18:21 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Stable

/-! # The image of ordinary Witt involutions

Use the intrinsic symmetric center of the pointed part, which is
preserved by every equivalence with the reverse. Anisotropy makes this
center either trivial or a single copy of sVec.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Stable
variable (X : Witt.Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
local notation "R" => P ⊓ centralizer (P)
variable {S T : ClosedSimpleClasses ℂ X.C}

theorem radical (an : IsCompletelyAnisotropic ℂ X.C)
    (d : ¬ IsMugerNondegenerate (P).Category) :
    ∃ j : LinearBraidedEmbedding ℂ (SVec ℂ) X.C, FusionImage.classes ℂ j.F j.ff = R := by
  have ne : (R) ≠ ⊥ := fun h => d ((P).nondegenerate_iff_inf_centralizer.mpr
    (h.trans bottom_eq_trivial))
  have gt := strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)
  rw [bottom_eq_trivial,fpDim_trivial] at gt
  have sym : (R) ≤ (R).centralizer :=
    inf_le_right.trans (centralizer_antitone inf_le_left)
  let := (R).inheritedSymmetry sym
  let := SymmetricFusionCategory.ofExisting ℂ (R).Category
  let := SimpleClass.fintype ℂ (R).Category
  have no : ¬ HasNontrivialTannakianSubcategory ℂ (R).Category := by
    intro h
    obtain ⟨D,c,f,t,l,⟨j⟩⟩ := h.map {F:=(R).property.ι,ff:=(R).property.fullyFaithfulι}
    let := SimpleClass.fintype ℂ D
    have z := Witt.trivial_tannakian (X:=X) an (tannakian_image j t)
    rw [← FusionImage.fpDim ℂ j.F j.ff,z,bottom_eq_trivial,fpDim_trivial] at l
    exact l.false
  have dim : fusionGlobalFPDim (C:=(R).Category) ℂ = 2 := by
    refine le_antisymm (le_of_not_gt fun h => no (exists_nontrivial_tannakian_of_symmetric h)) ?_
    let B : ClosedSimpleClasses ℂ (R).Category := ⊥
    have b : B.fpDim = 1 := by rw [show B = _ from bottom_eq_trivial,fpDim_trivial]
    have w := B.two_le_fpIndex (by
      intro hb
      rw [hb,fpDim_top] at b
      exact gt.ne b.symm)
    rwa [fpIndex,b,div_one] at w
  rcases tannakian_or_sVec_of_two ℂ (C:=(R).Category) dim with t|u
  · exact False.elim (ne (Witt.trivial_tannakian (X:=X) an (((R).tannakian_iff sym).mpr t)))
  obtain ⟨u⟩ := u
  let F := u.symm.equiv.functor ⋙ (R).property.ι
  let ff := u.symm.equiv.fullyFaithfulFunctor.comp (R).property.fullyFaithfulι
  refine ⟨{F:=F,ff:=ff},le_antisymm ?_ ?_⟩
  · intro i h
    obtain ⟨W,⟨e⟩⟩ := (show F.essImage i.rep from h)
    exact ((R).simple_rep i).mp ((R).property.prop_of_iso e (u.symm.equiv.functor.obj W).property)
  intro i h
  let W : (R).Category := ⟨i.rep,((R).simple_rep i).mpr h⟩
  exact ⟨u.equiv.functor.obj W,⟨(R).property.ι.mapIso (u.equiv.unitIso.app W).symm⟩⟩

end Stable

theorem involution (x : WittGroup ℂ) (h : 2 • x = 0) :
    baseChange ℂ x ∈ pointedImage ⊔ orderTwo := by
  obtain ⟨X,an,rfl⟩ := Witt.exists_anisotropic x
  let := SimpleClass.fintype ℂ X.C
  have eq : Witt.classOf X = Witt.classOf X.reverse := by
    rw [Witt.reverse_class,eq_neg_iff_add_eq_zero,← two_nsmul]
    exact h
  obtain ⟨r⟩ := Witt.anisotropic_unique eq an an.reverse
  by_cases d : IsMugerNondegenerate (ClosedSimpleClasses.invertibles ℂ X.C).Category
  · exact Stable.of_nondegenerate X an d r
  obtain ⟨j,e⟩ := Stable.radical X an d
  exact Stable.of_fermion X an j e r

end CatLib.SuperWitt
