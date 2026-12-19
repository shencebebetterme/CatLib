/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:30:58 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperDecomposition

/-! # Relative products in the super Witt category -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
namespace SuperAction
variable (h : SuperAction r)
include h

def ambient : SuperWitt.Model ℂ where
  C := C
  base := h.slight.some

def factor {A : Sub} (a : Z ≤ A) : SuperWitt.Model ℂ where
  C := A.Category
  base := (h.sub_super a).slight.some

/-- Multiplication of the two subcategories is a relative product over sVec.
The twist on exterior pairs is given by `Complementary.twist`. -/
def product {A : Sub} (a : Z ≤ A) :
    SuperWitt.Product (h.factor a)
      (h.factor (show Z ≤ A.centralizer from centralizer_antitone le_top)) h.ambient where
  left := (show LinearBraidedEmbedding ℂ A.Category C from
    { F := A.property.ι, ff := A.property.fullyFaithfulι })
  right := (show LinearBraidedEmbedding ℂ A.centralizer.Category C from
    { F := A.centralizer.property.ι, ff := A.centralizer.property.fullyFaithfulι })
  centralizer W := by
    change A.centralizer.property.ι.essImage W ↔ ∀ X : A.Category, Centralizes X.obj W
    constructor
    · rintro ⟨Y,⟨e⟩⟩ X
      have c : A.centralizer.property W := A.centralizer.property.prop_of_iso e Y.property
      rw [centralizer,centralizerClasses_property] at c
      exact (c X.obj X.property).symm
    intro c
    have mem : A.centralizer.property W := by
      rw [centralizer,centralizerClasses_property]
      exact fun X hx => (c ⟨X,hx⟩).symm
    exact ⟨⟨W,mem⟩,⟨Iso.refl _⟩⟩
  base_transparent V W := by
    let s := (h.sub_super a).slight.some
    let X := s.F.obj V
    have mem : (A ⊓ A.centralizer).property X.obj := by
      rw [property_inf]
      refine ⟨X.property,?_⟩
      rw [centralizer,centralizerClasses_property]
      exact fun Y hy => (centralizes_map_iff A.property.ι X ⟨Y,hy⟩).mpr
        ((s.transparent X).mp (s.F.obj_mem_essImage V) _)
    have c := (property_le_iff ..).mpr (h.center_le A) _ mem
    rw [centralizer,centralizerClasses_property,property_top] at c
    exact c W trivial

end SuperAction
end CatLib.Transitive
