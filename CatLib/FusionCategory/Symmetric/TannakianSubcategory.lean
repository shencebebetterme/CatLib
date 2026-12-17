/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:31:41 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.OddDimension
public import CatLib.FusionCategory.Symmetric.Dominant
public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.TensorCategory.Braided.SymmetricFusion

/-! # Nontrivial Tannakian subcategories of symmetric fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
universe u v

/-- A nontrivial symmetric fusion category with a braided fiber functor
and a fully faithful linear braided tensor embedding into C. -/
def HasNontrivialTannakianSubcategory (k : Type*) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [BraidedFusionCategory k C] : Prop :=
  ∃ (D : Type u) (_ : Category.{v} D) (_ : SymmetricFusionCategory k D), IsTannakian k D ∧
    1 < fusionGlobalFPDim (C := D) k ∧ Nonempty (LinearBraidedEmbedding k D C)

/-- Composing a Tannakian embedding with another braided embedding preserves
the nontrivial subcategory. -/
theorem HasNontrivialTannakianSubcategory.map {k : Type*} [Field k] [IsAlgClosed k] {C D : Type u}
    [Category.{v} C] [Category.{v} D] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    (h : HasNontrivialTannakianSubcategory k C) (e : LinearBraidedEmbedding k C D) :
    HasNontrivialTannakianSubcategory k D := by
  obtain ⟨T,cat,fusion,t,large,⟨j⟩⟩ := h
  exact ⟨T,cat,fusion,t,large,⟨j.trans e⟩⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

/-- The neutral category of a positive sign correction is Tannakian
for its inherited symmetry. -/
theorem Parity.neutral_isTannakian [Fintype (SimpleClass C)] (p : Parity C)
    (h : letI := p.koszul ℂ; IsPositiveSymmetric C) :
    IsTannakian ℂ (p.grading ℂ).neutralClasses.Category := by
  let S := (p.grading ℂ).neutralClasses
  apply IsPositiveSymmetric.isTannakian
  intro i
  have eq := p.signed_dimension h (X := i.rep.obj) (g := (1 : ℤˣ)) i.rep.property
  rw [← symmetricDimension_map ℂ S.property.ι i.rep, S.fpDim_obj]
  change symmetricDimension ℂ i.rep.obj = _
  simpa only [Units.val_one,Int.cast_one,one_mul] using eq

/-- Above Frobenius–Perron dimension two, the neutral category of the
sign grading is nontrivial, whether or not the odd component is present. -/
theorem exists_nontrivial_tannakian_of_symmetric (large : 2 < fusionGlobalFPDim (C := C) ℂ) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    HasNontrivialTannakianSubcategory ℂ C := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨p,h⟩ := exists_positive_symmetry C
  let S := (p.grading ℂ).neutralClasses
  have gt : 1 < S.fpDim := by
    rcases (p.grading ℂ).neutral_eq_top_or_twice_fpDim with all | twice
    · rw [show S = ⊤ from all,ClosedSimpleClasses.fpDim_top]
      linarith
    · change fusionGlobalFPDim (C := C) ℂ = 2 * S.fpDim at twice
      linarith
  let := SymmetricFusionCategory.ofExisting ℂ S.Category
  exact ⟨S.Category,inferInstance,inferInstance,p.neutral_isTannakian h,gt,
    ⟨{ F := S.property.ι, ff := S.property.fullyFaithfulι }⟩⟩

end CatLib
