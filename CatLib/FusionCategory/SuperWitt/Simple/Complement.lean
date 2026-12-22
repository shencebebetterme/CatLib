/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:07:06 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Piece

/-! # Relative products inside a fixed anisotropic category -/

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
variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}

def inclusion (l : T ≤ S) : LinearBraidedEmbedding ℂ T.Category S.Category := by
  let := BraidedFusionCategory.ofExisting ℂ T.Category
  let j : LinearBraidedEmbedding ℂ T.Category X.C :=
    { F := T.property.ι, ff := T.property.fullyFaithfulι }
  exact j.restrict S.property (fun V => (property_le_iff ..).mpr l _ V.property)

theorem inclusion_mem (l : T ≤ S) (W : S.Category) :
    (inclusion X l).F.essImage W ↔ T.property W.obj := by
  constructor
  · rintro ⟨V,⟨e⟩⟩
    exact T.property.prop_of_iso (S.property.ι.mapIso e) V.property
  · exact fun h => ⟨⟨W.obj,h⟩,⟨Iso.refl W⟩⟩

omit [Fintype (SimpleClass X.C)] in
theorem center_complement (h : E ≤ S) (T : Sub) : E ≤ S ⊓ T.centralizer :=
  le_inf h (centralizer_antitone le_top)

def split (an : IsCompletelyAnisotropic ℂ X.C) (ht : E ≤ T) (l : T ≤ S) :
    Product (piece X T ht an)
      (piece X (S ⊓ T.centralizer) (center_complement X (ht.trans l) T) an)
      (piece X S (ht.trans l) an) := by
  refine { left := inclusion X l
           right := inclusion X inf_le_left
           centralizer := ?_
           base_transparent := ?_ }
  · intro W
    rw [inclusion_mem]
    change (S ⊓ T.centralizer).property W.obj ↔
      ∀ V : T.Category, Centralizes ((inclusion X l).F.obj V) W
    rw [property_inf,centralizer,centralizerClasses_property]
    constructor
    · exact fun h V => (centralizes_map_iff S.property.ι _ _).mp (h.2 V.obj V.property).symm
    exact fun h => ⟨W.property,fun V hv =>
      ((centralizes_map_iff S.property.ι _ _).mpr (h ⟨V,hv⟩)).symm⟩
  · intro V W
    exact (centralizes_map_iff S.property.ι _ _).mp
      ((X.base.transparent _).mp (X.base.F.obj_mem_essImage V) W.obj)

/-- Computing the class in the ambient group avoids changing the lattice
of subcategories at each stage of the relative decomposition. -/
def pieceClass (an : IsCompletelyAnisotropic ℂ X.C) (S : Sub) : SuperWittGroup ℂ :=
  if h : E ≤ S then classOf (piece X S h an) else 0

theorem pieceClass_eq (an : IsCompletelyAnisotropic ℂ X.C) (h : E ≤ S) :
    pieceClass X an S = classOf (piece X S h an) := dite_eq_left h

variable (an : IsCompletelyAnisotropic ℂ X.C)

theorem pieceClass_add (ht : E ≤ T) (l : T ≤ S) :
    pieceClass X an T + pieceClass X an (S ⊓ T.centralizer) = pieceClass X an S := by
  rw [pieceClass_eq X an ht,pieceClass_eq X an (center_complement X (ht.trans l) T),
    pieceClass_eq X an (ht.trans l)]
  exact (split X an ht l).add

theorem pieceClass_center : pieceClass X an (E) = 0 := by
  have h := pieceClass_add X an (le_refl (E)) (le_refl (E))
  rw [meet X le_rfl an] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem pieceClass_top : pieceClass X an ⊤ = classOf X := by
  rw [pieceClass_eq X an le_top]
  let T : Sub := ⊤
  have all : T.property = ⊤ := property_top
  let := BraidedFusionCategory.ofExisting ℂ T.Category
  let j : LinearBraidedEmbedding ℂ T.Category X.C :=
    { F := T.property.ι, ff := T.property.fullyFaithfulι }
  let := j.ff.full
  let := j.ff.faithful
  let : j.F.EssSurj := ⟨fun W => ⟨⟨W,by rw [all]; trivial⟩,⟨Iso.refl W⟩⟩⟩
  let : j.F.IsEquivalence := {}
  let e : LinearBraidedEquivalence ℂ T.Category X.C :=
    { equiv := j.F.asEquivalence, braided := j.braided, additive := j.additive, linear := j.linear }
  exact of_equivalence e

end CatLib.SuperWitt
