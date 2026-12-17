/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:22:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.FusionCategory.Dimension.Subcategory

/-! # Inverse images of fusion subcategories

For a tensor functor `F : D ⥤ C`, pull back a fusion subcategory `S` by
requiring every constituent of `F.obj X` to lie in `S`. The neutral component
of a grading and the subcategory on the tensor unit are the two examples
used in gauging.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.Monoidal
open scoped Classical
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] [Fintype (SimpleClass C)]

namespace ClosedSimpleClasses

variable (S : ClosedSimpleClasses k C) (F : D ⥤ C) [F.Monoidal] [F.PreservesMonomorphisms]

/-- The inverse image `F⁻¹(S)` for a tensor functor preserving monomorphisms. -/
def comapTensor : ClosedSimpleClasses k D where
  mem i := S.property (F.obj i.rep)
  unit := S.property.prop_of_iso (εIso F ≪≫ (F.mapIso (fusionUnitClassRepIso k)).symm)
    S.property.prop_unit
  dual i hi := by
    let := simple_rightDual k i.rep
    let e := rightDualIso (mapExactPairing F i.rep (i.repᘁ : D))
      (inferInstance : ExactPairing (F.obj i.rep) ((F.obj i.rep)ᘁ : C))
    exact S.property.prop_of_iso (e.symm ≪≫ (F.mapIso (SimpleClass.repOfIso (i.repᘁ : D))).symm)
      (S.rightDual_mem hi)
  mul i j l hi hj nz := by
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hf
    exact S.property.prop_of_mono (F.map f)
      (S.property.prop_of_iso (μIso F _ _) (ObjectProperty.prop_tensor hi hj))

/-- Testing `X ∈ F⁻¹(S)` on all its simples is equivalent to testing `F.obj X ∈ S`. -/
theorem comapTensor_property [F.Additive] (X : D) :
    (S.comapTensor F).property X ↔ S.property (F.obj X) := by
  constructor
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
    let V (j : Fin n) := (v j).rep
    apply S.property.prop_of_iso ((F.mapIso e ≪≫ F.mapBiproduct V).symm)
    apply simpleSupport.biproduct S.mem
    intro j
    exact h (v j) ⟨biproduct.ι V j ≫ e.inv, by
      intro zero
      have z : biproduct.ι V j = 0 := (cancel_mono e.inv).mp (by simpa using zero)
      exact id_nonzero _ (by simpa [z] using (biproduct.ι_π_self V j).symm)⟩
  · rintro h i ⟨f,hf⟩
    let := mono_of_nonzero_from_simple hf
    exact S.property.prop_of_mono (F.map f) h

omit [Fintype (SimpleClass C)] in
theorem trivial_le : trivial k ≤ S := by
  rintro i (hi : i = fusionUnitClass k)
  exact hi.symm ▸ S.unit

omit [Fintype (SimpleClass C)] in
theorem trivial_property (X : C) :
    (trivial k).property X ↔ IsSumOfTensorUnits X :=
  simpleSupport_unit_iff k X

/-- The fusion subcategory `Vec` has dimension `1`. -/
theorem fpDim_trivial : (trivial (C := C) k).fpDim = 1 := by
  rw [fpDim_eq_sum, Finset.sum_filter]
  simp [show (trivial (C := C) k).mem = fun i => i = fusionUnitClass k from rfl,
    fusionFPDim_iso k (fusionUnitClassRepIso k)]

end ClosedSimpleClasses

variable {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- The neutral fusion subcategory `C₁` as a closed set of simple labels. -/
def FusionGrading.neutralClasses : ClosedSimpleClasses k C where
  mem i := γ.degree i = 1
  unit := γ.degree_unit
  dual i hi := by
    let := simple_rightDual k i.rep
    apply (γ.component_simple_rep 1 _).mp
    exact (γ.component k C 1).prop_of_iso (SimpleClass.repOfIso (i.repᘁ : C)).symm
      (γ.neutral_rightDual ((γ.component_simple_rep 1 i).mpr hi))
  mul i j l hi hj nz := by
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    apply (γ.component_simple_rep 1 l).mp
    let := mono_of_nonzero_from_simple hf
    exact (γ.component k C 1).prop_of_mono f (ObjectProperty.prop_tensor
      ((γ.component_simple_rep 1 i).mpr hi) ((γ.component_simple_rep 1 j).mpr hj))

end CatLib
