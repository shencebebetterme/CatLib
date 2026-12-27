/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:38:16 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.DimensionTwo
public import CatLib.FusionCategory.SuperWitt.TannakianTransfer

/-! # The two-dimensional Müger center under change of field

Compare the full subcategories of transparent objects via their labels.
If the target center is Tannakian it supplies the desired subcategory
directly. Otherwise dimension two identifies it with sVec.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section
variable {k l : Type*} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
    {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D]

theorem CommonBraidedForm.pull_center (r : CommonBraidedForm k l C D) :
    r.pull (centralizerClasses l ⊤) = centralizerClasses k ⊤ := by
  apply SetLike.ext
  intro i
  change braidedCentralizer (⊤ : ObjectProperty D) (r.labels i).rep ↔
    braidedCentralizer (⊤ : ObjectProperty C) i.rep
  rw [transparent_iff_simple l,transparent_iff_simple k]
  constructor
  · exact fun h j => (r.centralizes i j).mpr (h _)
  · intro h v
    obtain ⟨j,rfl⟩ := r.labels.surjective v
    exact (r.centralizes i j).mp (h j)

variable [CharZero k]

/-- Slight degeneracy determines the FP dimension of the Müger center. -/
theorem SuperCenter.center_dimension [Fintype (SimpleClass C)] (s : SuperCenter k C) :
    (centralizerClasses k (⊤ : ObjectProperty C)).fpDim = 2 := by
  let := SimpleClass.fintype k (SVec k)
  have eq : centralizerClasses k (⊤ : ObjectProperty C) = FusionImage.classes k s.F s.ff := by
    apply SetLike.ext
    intro i
    change braidedCentralizer (⊤ : ObjectProperty C) i.rep ↔ s.F.essImage i.rep
    rw [s.transparent]
    exact ⟨fun h X => h X trivial,fun h X _ => h X⟩
  rw [eq,FusionImage.fpDim,SVec.globalFPDim]

end

variable {k l : Type} [Field k] [Field l] [IsAlgClosed k] [IsAlgClosed l]
    {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D]

variable [CharZero k]

/-- A center of dimension two is either a transparent copy of sVec or
is itself Tannakian. -/
theorem slight_or_center_tannakian [Fintype (SimpleClass C)]
    (dim : (centralizerClasses k (⊤ : ObjectProperty C)).fpDim = 2) :
    IsSlightlyDegenerate k C ∨ IsTannakian k (centralizerClasses k (⊤ : ObjectProperty C)).Category := by
  let Z := centralizerClasses k (⊤ : ObjectProperty C)
  let := SymmetricFusionCategory.ofExisting k Z.Category
  rcases tannakian_or_sVec_of_two k (C := Z.Category) dim with tan | sup
  · exact Or.inr tan
  · let G := sup.some.symm
    let F := G.equiv.functor ⋙ Z.property.ι
    have eq (W : C) : Z.property W ↔ ∀ V, Centralizes W V := by
      rw [show Z.property = _ from centralizerClasses_property k (⊤ : ObjectProperty C)]
      exact ⟨fun h X => h X trivial,fun h X _ => h X⟩
    refine Or.inl ⟨{ F := F
                     ff := G.equiv.fullyFaithfulFunctor.comp Z.property.fullyFaithfulι
                     transparent := fun W => ?_ }⟩
    rw [← eq]
    constructor
    · rintro ⟨X,⟨a⟩⟩
      exact Z.property.prop_of_iso a (G.equiv.functor.obj X).property
    · intro h
      let X : Z.Category := ⟨W,h⟩
      exact ⟨G.equiv.inverse.obj X,⟨Z.property.ι.mapIso (G.equiv.counitIso.app X)⟩⟩

/-- A center of dimension two is either a transparent copy of sVec or
a nontrivial Tannakian subcategory. -/
theorem slight_or_tannakian_of_center_two [Fintype (SimpleClass C)]
    (dim : (centralizerClasses k (⊤ : ObjectProperty C)).fpDim = 2) :
    IsSlightlyDegenerate k C ∨ HasNontrivialTannakianSubcategory k C := by
  let Z := centralizerClasses k (⊤ : ObjectProperty C)
  let := SymmetricFusionCategory.ofExisting k Z.Category
  rcases slight_or_center_tannakian (k := k) (C := C) dim with s | tan
  · exact Or.inl s
  · have large : 1 < Z.fpDim := dim.symm ▸ (by norm_num : (1 : ℝ) < 2)
    exact Or.inr ⟨Z.Category,inferInstance,inferInstance,tan,large,
      ⟨{ F := Z.property.ι, ff := Z.property.fullyFaithfulι }⟩⟩

theorem CommonBraidedForm.slight_or_tannakian [CharZero l] (r : CommonBraidedForm k l C D)
    (s : SuperCenter k C) : IsSlightlyDegenerate l D ∨ HasNontrivialTannakianSubcategory l D := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype l D
  apply slight_or_tannakian_of_center_two
  rw [← r.fpDim_pull, r.pull_center,s.center_dimension]

end CatLib
