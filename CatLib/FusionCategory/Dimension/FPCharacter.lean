/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:04:41 +08:00
-/
module

public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # The Frobenius–Perron character on the Grothendieck ring

The uniqueness of the nonnegative character gives functoriality for additive
functors between fusion categories preserving the unit and tensor up to isomorphism.
See EGNO, *Tensor Categories*, Propositions 3.3.6 and 4.5.7.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCategory.FrobeniusPerron
open scoped Classical

variable (k : Type*) [Field k] {C D : Type*}
  [Category* C] [FusionCategory k C]

/-- The real Frobenius–Perron character on the ring of classes of actual objects. -/
def fusionFPCharacter : GrothendieckRing C →+* ℝ := by
  let := AdmitsFusion.ofExisting k C
  exact GrothendieckRing.lift TensorCategory.FPdim FPdim_eq_of_iso
    (fun _ h => FPdim_shortExact k h) (FPdim_tensor k) (FPdim_unit k)

@[simp] theorem fusionFPCharacter_of (X : C) :
    fusionFPCharacter k (GrothendieckRing.of X) = fusionFPDim k X :=
  by simp only [fusionFPCharacter, GrothendieckRing.lift_of, fusionFPDim]

/-- Nonnegativity on simple representatives characterizes the dimension on every object. -/
theorem fusionFPDim_unique (χ : GrothendieckRing C →+* ℝ)
    (hn : ∀ i : SimpleClass C, 0 ≤ χ (GrothendieckRing.of i.rep)) (X : C) :
    χ (GrothendieckRing.of X) = fusionFPDim k X := by
  let := AdmitsFusion.ofExisting k C
  apply (FPdim_eq_of_ringHom_nonneg k χ _ X).symm
  intro Y hY
  rw [← GrothendieckRing.of_iso (SimpleClass.repOfIso Y)]
  exact hn _

theorem fusionFPDim_iso {X Y : C} (e : X ≅ Y) : fusionFPDim k X = fusionFPDim k Y :=
  FPdim_eq_of_iso e

theorem fusionFPDim_tensor (X Y : C) :
    fusionFPDim k (X ⊗ Y) = fusionFPDim k X * fusionFPDim k Y := by
  let := AdmitsFusion.ofExisting k C
  exact FPdim_tensor k X Y

/-- Sum the squared dimensions using any finite numbering of the simple classes. -/
theorem fusionGlobalFPDim_numbering {I : Type*} [Fintype I] (e : I ≃ SimpleClass C) :
    fusionGlobalFPDim (C := C) k = ∑ i, fusionFPDim k (e i).rep ^ 2 := by
  rw [fusionGlobalFPDim, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]

/-- Every simple representative has strictly positive Frobenius–Perron dimension. -/
theorem fusionFPDim_rep_pos (i : SimpleClass C) : 0 < fusionFPDim k i.rep := by
  let := AdmitsFusion.ofExisting k C
  exact zero_lt_one.trans_le (one_le_FPdim k i.rep (Simple.not_isZero _))

/-- A simple object and its right dual have the same Frobenius–Perron dimension. -/
theorem fusionFPDim_dual_rep (i : SimpleClass C) :
    fusionFPDim k (i.repᘁ : C) = fusionFPDim k i.rep := by
  let := AdmitsFusion.ofExisting k C
  exact GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k i.rep (i.repᘁ)

section
variable (l : Type*) [Field l] [Category* D] [FusionCategory l D]

/-- A comparison of tensor products and units suffices for any additive
functor between fusion categories, even over unrelated ground fields. -/
theorem fusionFPDim_map_between (F : C ⥤ D) [F.Additive]
    (tensor : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) (unit : F.obj (𝟙_ C) ≅ 𝟙_ D) (X : C) :
    fusionFPDim l (F.obj X) = fusionFPDim k X := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting l D
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  obtain ⟨_, _⟩ := exact_of_all_projective F
  exact FPdim_map_of_iso k l F (fun _ h => h.map_of_exact F)
    (fun X Y => (tensor X Y).symm) unit.symm X

end

variable [Category* D] [FusionCategory k D]

/-- An additive functor preserving tensor products and the unit up to isomorphism
preserves the Frobenius–Perron dimension of every object. -/
theorem fusionFPDim_map (F : C ⥤ D) [F.Additive]
    (tensor : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) (unit : F.obj (𝟙_ C) ≅ 𝟙_ D) (X : C) :
    fusionFPDim k (F.obj X) = fusionFPDim k X :=
  fusionFPDim_map_between k k F tensor unit X

end CatLib
