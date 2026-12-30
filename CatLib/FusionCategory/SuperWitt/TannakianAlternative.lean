/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:33:06 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.TannakianSubcategory
public import CatLib.FusionCategory.SuperWitt.Basic

/-! # Detecting a Tannakian subcategory in an enlarged symmetric center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- If a transparent copy of sVec does not exhaust the symmetric center,
the center contains a nontrivial Tannakian subcategory. -/
theorem LinearBraidedEmbedding.superCenter_or_tannakian (j : LinearBraidedEmbedding ℂ (SVec ℂ) C)
    (transparent : ∀ X Y, Centralizes (j.F.obj X) Y) :
    (∀ W, j.F.essImage W ↔ ∀ Y, Centralizes W Y) ∨ HasNontrivialTannakianSubcategory ℂ C := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (SVec ℂ)
  let Z := centralizerClasses ℂ (⊤ : ObjectProperty C)
  let I := FusionImage.classes ℂ j.F j.ff
  have zprop (W : C) : Z.property W ↔ ∀ Y, Centralizes W Y := by
    rw [show Z.property = _ from centralizerClasses_property ℂ (⊤ : ObjectProperty C)]
    exact ⟨fun h V => h V trivial,fun h V _ => h V⟩
  have le : I ≤ Z := (ClosedSimpleClasses.property_le_iff ..).mp (fun W h => by
    obtain ⟨X,⟨e⟩⟩ := (FusionImage.property ℂ j.F j.ff _).mp h
    exact (zprop W).mpr fun Y => ((transparent X Y).symm.of_mono_right e.inv).symm)
  rcases le.eq_or_lt with eq | lt
  · left
    intro W
    rw [← zprop,← eq]
    exact (FusionImage.property ℂ j.F j.ff W).symm
  · right
    have gt := ClosedSimpleClasses.strictMono_fpDim lt
    rw [show I.fpDim = _ from FusionImage.fpDim ℂ j.F j.ff,SVec.globalFPDim] at gt
    let := SymmetricFusionCategory.ofExisting ℂ Z.Category
    have tan := exists_nontrivial_tannakian_of_symmetric (C := Z.Category) gt
    exact tan.map { F := Z.property.ι, ff := Z.property.fullyFaithfulι }

/-- Restrict the specified marking to a fusion subcategory containing
its image. The absence of nontrivial Tannakian subcategories ensures
that this is the whole symmetric center of the subcategory. -/
def SuperCenter.restrictOfNoTannakian [Fintype (SimpleClass C)] (s : SuperCenter ℂ C)
    (D : ClosedSimpleClasses ℂ C) (inc : ∀ X, D.property (s.F.obj X))
    (nt : ¬ HasNontrivialTannakianSubcategory ℂ C) :
    letI := BraidedFusionCategory.ofExisting ℂ D.Category
    SuperCenter ℂ D.Category := by
  let := BraidedFusionCategory.ofExisting ℂ D.Category
  let j := s.toLinearBraidedEmbedding.restrict D.property inc
  have tr (X : SVec ℂ) (Y : D.Category) : Centralizes (j.F.obj X) Y :=
    (centralizes_map_iff D.property.ι _ _).mp ((s.transparent _).mp (s.F.obj_mem_essImage X) Y.obj)
  have no : ¬ HasNontrivialTannakianSubcategory ℂ D.Category := fun bad =>
    nt (bad.map { F := D.property.ι, ff := D.property.fullyFaithfulι })
  exact { j with transparent := (j.superCenter_or_tannakian tr).resolve_right no }

/-- The original copy of sVec remains transparent in every intermediate
fusion subcategory. It either is its center, or there is already a
nontrivial Tannakian subcategory of the ambient category. -/
theorem SuperCenter.restrict_or_tannakian [Fintype (SimpleClass C)] (s : SuperCenter ℂ C) (D : ClosedSimpleClasses ℂ C)
    (inc : s.F.essImage ≤ D.property) :
    letI := BraidedFusionCategory.ofExisting ℂ D.Category
    IsSlightlyDegenerate ℂ D.Category ∨ HasNontrivialTannakianSubcategory ℂ C := by
  let := BraidedFusionCategory.ofExisting ℂ D.Category
  by_cases nt : HasNontrivialTannakianSubcategory ℂ C
  · exact .inr nt
  · exact .inl ⟨s.restrictOfNoTannakian D (fun X => inc _ (s.F.obj_mem_essImage X)) nt⟩

end CatLib
