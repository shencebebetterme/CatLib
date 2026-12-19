/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:24:42 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperSubcategory
public import CatLib.FusionCategory.Symmetric.TannakianSubcategory
public import CatLib.FusionCategory.Symmetric.ProperCondensation
public import CatLib.FusionCategory.Dimension.DimensionOne

/-! # No nontrivial Tannakian subcategory under super-transitivity -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
theorem SuperAction.no_tannakian (h : SuperAction r) :
    ¬ HasNontrivialTannakianSubcategory ℂ C := by
  rintro ⟨T,cat,fus,tan,gt,⟨j⟩⟩
  let A := FusionImage.classes ℂ j.F j.ff
  have sym : A ≤ A.centralizer := by
    apply (property_le_iff ..).mp
    intro Y hy
    obtain ⟨X,⟨e⟩⟩ := (FusionImage.property ℂ j.F j.ff Y).mp hy
    apply (j.centralizer_mem Y).mpr
    exact fun W => ((j.centralizes W X).mpr (centralizes_of_symmetric W X)).of_mono_right e.inv
  apply gt.ne'
  apply (fusionGlobalFPDim_eq_one_iff_unitClass ℂ).mpr
  intro i
  let := FusionImage.simple ℂ j.F j.ff i.rep
  let s := h.slight.some
  have tr := (property_le_iff ..).mpr (h.symmetric A sym) _
    ((FusionImage.property ℂ j.F j.ff _).mpr (j.F.obj_mem_essImage i.rep))
  rw [centralizer,centralizerClasses_property,property_top] at tr
  rcases s.simple_iso_unit_or_odd (j.F.obj i.rep) (fun Y => tr Y trivial) with e|e
  · let := FusionCategory.simpleUnit (C := T) ℂ
    exact i.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr
      ⟨j.ff.preimageIso (e.some ≪≫ Functor.Monoidal.εIso j.F)⟩)
  have eq : drinfeldDimension ℂ (j.F.obj i.rep) = drinfeldDimension ℂ (s.F.obj (SVec.oddLine ℂ)) :=
    quantumDimension_conjugate ℂ e.some _ _ (drinfeldIso_natural e.some.hom)
  rw [drinfeldDimension_map,drinfeldDimension_map,SVec.drinfeldDimension_oddLine,
    ← symmetricDimension_eq_drinfeldDimension,tan.positive i] at eq
  have bad := congrArg Complex.re eq
  simp at bad
  linarith [fusionFPDim_rep_pos ℂ i]
end CatLib.Transitive
