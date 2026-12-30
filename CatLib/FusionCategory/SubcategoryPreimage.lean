/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:14:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.FusionCategory.SubcategoryLattice
public import CatLib.TensorCategory.Semisimple.TensorSupport

/-! # Inverse images of fusion subcategories

Pull back a full fusion subcategory along a tensor functor preserving
monomorphisms. If the functor is additive, the inverse image detects
arbitrary objects and commutes with composition of tensor functors.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.Monoidal
open scoped Classical
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D]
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

/-- Inverse images respect inclusion. -/
theorem comapTensor_mono [IsAlgClosed k] : Monotone fun S : ClosedSimpleClasses k C => S.comapTensor F :=
  fun _ _ h i hi => (property_le_iff _ _).mpr h (F.obj i.rep) hi

/-- Pulling back twice amounts to pulling back along the composite. -/
theorem comapTensor_comp [F.Additive] {B : Type*} [Category* B] [FusionCategory k B]
    (G : B ⥤ D) [G.Monoidal] [G.PreservesMonomorphisms] :
    (S.comapTensor F).comapTensor G = S.comapTensor (G ⋙ F) :=
  SetLike.ext fun i => S.comapTensor_property F (G.obj i.rep)

/-- Pullback along the identity tensor functor. -/
@[simp] theorem comapTensor_id : S.comapTensor (𝟭 C) = S :=
  SetLike.ext fun i => S.simple_rep i

end CatLib.ClosedSimpleClasses
