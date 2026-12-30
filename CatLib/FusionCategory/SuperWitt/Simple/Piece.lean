/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:05:52 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.CenterInterval
public import CatLib.FusionCategory.SuperWitt.Simple.Orthogonality
public import CatLib.FusionCategory.SuperWitt.Anisotropic
public import CatLib.FusionCategory.SuperWitt.TannakianAlternative
public import CatLib.FusionCategory.EtaleTransport

/-! # Subcategories over sVec in the absence of Tannakian subcategories -/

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

theorem anisotropic_of_embedding {k C D : Type*} [Field k] [IsAlgClosed k]
    [Category* C] [BraidedFusionCategory k C] [Category* D] [BraidedFusionCategory k D]
    (j : LinearBraidedEmbedding k C D) (a : IsCompletelyAnisotropic k D) :
    IsCompletelyAnisotropic k C :=
  a.of_embedding j.F j.ff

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

def pieceBase (h : E ≤ S) (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) :
    SuperCenter ℂ S.Category :=
  X.base.restrictOfNoTannakian S (base_mem_of_le X h) nt

def piece (S : Sub) (h : E ≤ S) (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) : Model ℂ where
  C := S.Category
  fusion := BraidedFusionCategory.ofExisting ℂ _
  base := pieceBase X h nt

theorem meet (h : E ≤ S) (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) :
    S ⊓ S.centralizer = E := by
  refine le_antisymm ?_ (le_inf h (centralizer_antitone le_top))
  rw [X.transparent_eq]
  intro i hi
  let V : S.Category := ⟨i.rep,(S.simple_rep _).mpr hi.1⟩
  have m := ((pieceBase X h nt).transparent V).mpr fun Y =>
    (centralizes_map_iff S.property.ι _ _).mp (hi.2 _ Y.property)
  exact (LinearBraidedEmbedding.restrict_essImage X.base.toLinearBraidedEmbedding
    S.property (base_mem_of_le X h) V).mp m

theorem piece_anisotropic (h : E ≤ S) (an : IsCompletelyAnisotropic ℂ X.C) :
    IsCompletelyAnisotropic ℂ (piece X S h (no_tannakian X an)).C :=
  by
    let := BraidedFusionCategory.ofExisting ℂ S.Category
    exact anisotropic_of_embedding (C:=S.Category)
      { F := S.property.ι, ff := S.property.fullyFaithfulι } an

end CatLib.SuperWitt
