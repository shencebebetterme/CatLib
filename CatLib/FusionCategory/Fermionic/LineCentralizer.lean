/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:34:04 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.LinePair
public import CatLib.FusionCategory.Fermionic.Extension

/-! # Minimal extensions from fermionic simple currents -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C} {f : SimpleClass C}

open Transitive
variable [Fintype (SimpleClass C)]

theorem restricted_fp (A : Sub) (i : SimpleClass A.Category) :
    fusionFPDim ℂ i.rep = fusionFPDim ℂ (A.simpleEquiv i).val.rep :=
  (A.fpDim_obj i.rep).trans (fusionFPDim_iso ℂ (A.underlyingRepIso i).symm)

theorem restricted_positive (A : Sub) (hr : PositiveRibbon r) :
    letI := BraidedFusionCategory.ofExisting ℂ A.Category
    PositiveRibbon (A.restrictRibbon r) := by
  let := BraidedFusionCategory.ofExisting ℂ A.Category
  intro i
  rw [factor_dim,restricted_fp,hr]

theorem restricted_center (A : Sub) (i : SimpleClass A.Category) :
    letI := BraidedFusionCategory.ofExisting ℂ A.Category
    i ∈ (⊤ : ClosedSimpleClasses ℂ A.Category).centralizer ↔
      (A.simpleEquiv i).val ∈ A.centralizer := by
  let := BraidedFusionCategory.ofExisting ℂ A.Category
  rw [centralizer,property_top]
  constructor
  · intro t Y hY
    have h := (centralizes_map_iff A.property.ι i.rep ⟨Y,hY⟩).mpr (t _ (by trivial))
    exact (h.symm.of_mono_right (A.underlyingRepIso i).hom).symm
  intro t Y _
  exact (centralizes_map_iff A.property.ι i.rep Y).mp
    (((t Y.obj Y.property).symm.of_mono_right (A.underlyingRepIso i).inv).symm)

namespace LinePair

variable (h : LinePair f)
include h

/-- The internal center of the centralizer is the original two-label
subcategory. The twist rules out the Tannakian case. -/
theorem slight (nd : IsMugerNondegenerate C) (hr : PositiveRibbon r)
    (tw : twistScalar ℂ r f = -1) (z : Centralizes f.rep f.rep) :
    IsSlightlyDegenerate ℂ h.classes.centralizer.Category := by
  let A := h.classes.centralizer
  let := BraidedFusionCategory.ofExisting ℂ A.Category
  let := SimpleClass.fintype ℂ A.Category
  obtain ⟨i,e⟩ := A.simpleEquiv.surjective ⟨f,(h.mem f).mpr z⟩
  have eq : (A.simpleEquiv i).val = f := congrArg Subtype.val e
  have ne : i ≠ fusionUnitClass ℂ := fun p => h.different
    (eq.symm.trans ((congrArg (fun j => (A.simpleEquiv j).val) p).trans A.unit_label))
  have fp : fusionFPDim ℂ i.rep = 1 := by rw [restricted_fp,eq,h.fp]
  apply slight_of_line (r:=A.restrictRibbon r) ne fp
  · rw [restricted_positive A hr i,fp,Complex.ofReal_one]
  · rw [← factor_twist,eq,tw]
  intro j
  have d : A.centralizer = h.classes :=
    h.classes.doubleCentralizer_of_ambient_nondegenerate nd
  rw [restricted_center,d]
  change (A.simpleEquiv j).val = u ∨ (A.simpleEquiv j).val = f ↔ _
  rw [← eq,← A.unit_label]
  simp only [Subtype.val_inj,Equiv.apply_eq_iff_eq]

theorem extension (nd : IsMugerNondegenerate C) (hr : PositiveRibbon r)
    (tw : twistScalar ℂ r f = -1) (z : Centralizes f.rep f.rep) :
    ∃ b : SuperCenter ℂ h.classes.centralizer.Category,
      letI := BraidedFusionCategory.ofExisting ℂ h.classes.centralizer.Category
      Extends { C := h.classes.centralizer.Category, base := b } (Witt.ofCategory ℂ C nd) := by
  let A := h.classes.centralizer
  let := BraidedFusionCategory.ofExisting ℂ A.Category
  obtain ⟨b⟩ := h.slight nd hr tw z
  let B : SuperWitt.Model ℂ := { C := A.Category, base := b }
  let j : LinearBraidedEmbedding ℂ B.C (Witt.ofCategory ℂ C nd).C :=
    { F := A.property.ι, ff := A.property.fullyFaithfulι }
  exact ⟨b,j,(SuperWitt.isMinimalExtension_iff _).mpr (h.half nd)⟩

end LinePair
end CatLib.Fermionic
