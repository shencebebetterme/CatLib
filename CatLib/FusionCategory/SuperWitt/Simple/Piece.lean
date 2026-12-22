/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:05:52 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Orthogonality
public import CatLib.FusionCategory.SuperWitt.Anisotropic
public import CatLib.FusionCategory.SuperWitt.TannakianAlternative
public import CatLib.FusionCategory.LagrangianTransport

/-! # Subcategories over sVec in an anisotropic model -/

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

open scoped CategoryTheory.Obj in
theorem anisotropic_of_embedding {k C D : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Category* C] [BraidedFusionCategory k C] [Category* D] [BraidedFusionCategory k D]
    (j : LinearBraidedEmbedding k C D) (a : IsCompletelyAnisotropic k D) :
    IsCompletelyAnisotropic k C := by
  intro A m h
  by_contra ne
  have d := two_le_fusionFPDim_of_nontrivial_algebra k A h.not_isZero ne
  obtain ⟨e⟩ := a _ (h.map j.F j.ff)
  have eq : fusionFPDim k (𝟙_ D) = fusionFPDim k (j.F.obj A) :=
    fusionFPDim_iso k ((Mon.forget D).mapIso e)
  rw [fusionFPDim_unit,fusionFPDim_map k j.F (fun V W => (Functor.Monoidal.μIso j.F V W).symm)
    (Functor.Monoidal.εIso j.F).symm] at eq
  linarith

variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}
variable (a : IsCompletelyAnisotropic ℂ X.C)

include a in
theorem no_tannakian : ¬ HasNontrivialTannakianSubcategory ℂ X.C := by
  rintro ⟨D,c,f,h,d,⟨j⟩⟩
  let := SimpleClass.fintype ℂ D
  have e := trivial_tannakian X a _ (tannakian_image j h)
  rw [← FusionImage.fpDim ℂ j.F j.ff,e,bottom_eq_trivial,fpDim_trivial] at d
  exact d.false

omit [Fintype (SimpleClass X.C)] in
theorem center_le_pointed : E ≤ P := by
  rw [X.transparent_eq]
  intro i h
  rcases X.base.simple_iso_unit_or_odd i.rep ((X.base.transparent _).mp h) with u|o
  · exact isTensorInvertible_unit.of_iso u.some.symm
  exact ((SVec.oddLine_invertible ℂ).map X.base.F).of_iso o.some.symm

omit [Fintype (SimpleClass X.C)] in
theorem base_mem_of_le (h : E ≤ S) (V : SVec ℂ) : S.property (X.base.F.obj V) := by
  rw [X.transparent_eq] at h
  exact (property_le_iff ..).mpr h _ ((FusionImage.property ..).mpr (X.base.F.obj_mem_essImage V))

def pieceBase (h : E ≤ S) (an : IsCompletelyAnisotropic ℂ X.C) :
    SuperCenter ℂ S.Category := by
  let := BraidedFusionCategory.ofExisting ℂ S.Category
  let j := X.base.toLinearBraidedEmbedding.restrict S.property (base_mem_of_le X h)
  have tr (V : SVec ℂ) (Y : S.Category) : Centralizes (j.F.obj V) Y :=
    (centralizes_map_iff S.property.ι _ _).mp
      ((X.base.transparent _).mp (X.base.F.obj_mem_essImage V) Y.obj)
  have no : ¬ HasNontrivialTannakianSubcategory ℂ S.Category := fun bad =>
    no_tannakian X an (bad.map { F := S.property.ι, ff := S.property.fullyFaithfulι })
  exact { j with transparent := (j.superCenter_or_tannakian tr).resolve_right no }

def piece (S : Sub) (h : E ≤ S) (an : IsCompletelyAnisotropic ℂ X.C) : Model ℂ where
  C := S.Category
  fusion := BraidedFusionCategory.ofExisting ℂ _
  base := pieceBase X h an

theorem meet (h : E ≤ S) (an : IsCompletelyAnisotropic ℂ X.C) :
    S ⊓ S.centralizer = E := by
  refine le_antisymm ?_ (le_inf h (centralizer_antitone le_top))
  rw [X.transparent_eq]
  intro i hi
  let V : S.Category := ⟨i.rep,(S.simple_rep _).mpr hi.1⟩
  have m := ((pieceBase X h an).transparent V).mpr fun Y =>
    (centralizes_map_iff S.property.ι _ _).mp (hi.2 _ Y.property)
  exact (LinearBraidedEmbedding.restrict_essImage X.base.toLinearBraidedEmbedding
    S.property (base_mem_of_le X h) V).mp m

theorem piece_anisotropic (h : E ≤ S) (an : IsCompletelyAnisotropic ℂ X.C) :
    IsCompletelyAnisotropic ℂ (piece X S h an).C :=
  by
    let := BraidedFusionCategory.ofExisting ℂ S.Category
    exact anisotropic_of_embedding (C:=S.Category)
      { F := S.property.ι, ff := S.property.fullyFaithfulι } an

end CatLib.SuperWitt
