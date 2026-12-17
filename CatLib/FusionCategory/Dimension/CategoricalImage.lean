/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:36:18 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalUnit
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.FusionCategory.Dimension.DimensionOne
public import CatLib.FusionCategory.EssentialImage
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Categorical dimensions of tensor images and rank-one fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

/-- If the global FP dimension is one, the sole simple has squared norm one. -/
theorem categoricalDimOfIso_eq_one_of_globalFPDim_eq_one (h : fusionGlobalFPDim (C := C) k = 1)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) : categoricalDimOfIso k s = 1 := by
  let := SimpleClass.fintype k C
  have eq : (⊤ : ClosedSimpleClasses k C) = ClosedSimpleClasses.trivial k := by
    apply SetLike.ext
    intro i
    exact ⟨fun _ => (fusionGlobalFPDim_eq_one_iff_unitClass k).mp h i, fun _ => True.intro⟩
  rw [← ClosedSimpleClasses.categoricalDim_top s, eq, ClosedSimpleClasses.categoricalDim_trivial]

namespace FusionImage
/-- A fully faithful linear tensor functor identifies the intrinsic categorical
dimension of its source with the dimension of its full fusion image. -/
theorem categoricalDim (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (classes k F ff).categoricalDim = categoricalDimOfIso k s := by
  let := SimpleClass.fintype k D
  let S := classes k F ff
  let := S.fusionCategory
  let := SimpleClass.fintype k S.Category
  let h (X : C) : S.property (F.obj X) := (property k F ff _).mpr (F.obj_mem_essImage X)
  let L := S.property.lift F h
  let := ff.full
  let := ff.faithful
  let mon := monoidalLift S.property F h
  let : L.Linear k := ⟨fun f r => S.property.hom_ext (F.map_smul r f)⟩
  let : L.EssSurj := ⟨fun Y => by
    obtain ⟨X,⟨e⟩⟩ := (property k F ff Y.obj).mp Y.property
    exact ⟨X,⟨S.property.isoMk e⟩⟩⟩
  let : L.IsEquivalence := {}
  let : L.asEquivalence.functor.Monoidal := mon
  let : L.asEquivalence.functor.Linear k := inferInstanceAs (L.Linear k)
  let t := simpleDoubleDualIso (C := S.Category) k
  rw [S.categoricalDim_eq_intrinsic t]
  exact (categoricalDimOfIso_equivalence k s t L.asEquivalence).symm

end FusionImage
end CatLib
