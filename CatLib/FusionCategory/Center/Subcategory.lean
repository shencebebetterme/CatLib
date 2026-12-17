/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:58:30 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.MugerLattice
public import CatLib.FusionCategory.Center.NondegeneratePairs

/-! # Fusion subcategories and the two braided sections of the center

The inverse image under central forgetting is a fusion subcategory. The
positive and negative sections are mutual centralizers inside the center.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] fusionCategory_center

/-- A central simple belongs to the inverse image when all the simple constituents
of its underlying object belong to the fusion subcategory. -/
def underlyingClasses (S : ClosedSimpleClasses k C) : ClosedSimpleClasses k (Center C) where
  mem i := S.property i.rep.1
  unit := S.property.prop_of_iso ((Center.forget C).mapIso (fusionUnitClassRepIso k)).symm S.property.prop_unit
  dual i hi := by
    let := simple_rightDual k i.rep
    exact S.property.prop_of_iso ((Center.forget C).mapIso (SimpleClass.repOfIso (i.repᘁ : Center C))).symm
      (S.rightDual_mem hi)
  mul i j l hi hj nz := by
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hf
    exact S.property.prop_of_mono ((Center.forget C).map f) (ObjectProperty.prop_tensor hi hj)

theorem underlyingClasses_property (S : ClosedSimpleClasses k C) (Z : Center C) :
    (underlyingClasses S).property Z ↔ S.property Z.1 := by
  constructor
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k Z
    let V (j : Fin n) := (v j).rep
    have mem (j : Fin n) : S.property (V j).1 := by
      have nz : biproduct.ι V j ≫ e.inv ≠ 0 := by
        intro zero
        have z : biproduct.ι V j = 0 := (cancel_mono e.inv).mp (by simpa using zero)
        exact id_nonzero _ (by simpa [z] using (biproduct.ι_π_self V j).symm)
      exact h _ ⟨_, nz⟩
    apply S.property.prop_of_iso (((Center.forget C).mapIso e ≪≫ (Center.forget C).mapBiproduct V).symm)
    rintro i ⟨f,hf⟩
    by_contra hn
    apply hf
    apply biproduct.hom_ext
    intro j
    rw [zero_comp]
    by_contra nz
    exact hn (mem j i ⟨_,nz⟩)
  · rintro h i ⟨f,hf⟩
    let := mono_of_nonzero_from_simple hf
    exact S.property.prop_of_mono ((Center.forget C).map f) h

section Sections
variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]

/-- Testing against every reverse lift characterizes the positive crossing. -/
theorem centralizes_negative_iff (Z : Center A) (U : A) :
    Centralizes Z (reverseBraided.obj U) ↔ (Z.2.β U).hom = (β_ Z.1 U).hom := by
  constructor
  · intro h
    have q := congrArg Center.Hom.f h
    change (Z.2.β U).hom ≫ (β_ Z.1 U).inv = 𝟙 _ at q
    exact (cancel_mono (β_ Z.1 U).inv).mp (q.trans (Iso.hom_inv_id _).symm)
  · intro h
    apply Center.ext
    change (Z.2.β U).hom ≫ (β_ Z.1 U).inv = 𝟙 _
    rw [h, Iso.hom_inv_id]

/-- Testing against every positive lift characterizes the negative crossing. -/
theorem centralizes_positive_iff (Z : Center A) (U : A) :
    Centralizes Z ((Center.ofBraided A).obj U) ↔ (Z.2.β U).hom = (β_ U Z.1).inv := by
  constructor
  · intro h
    have q := congrArg Center.Hom.f h
    change (Z.2.β U).hom ≫ (β_ U Z.1).hom = 𝟙 _ at q
    exact (cancel_mono (β_ U Z.1).hom).mp (q.trans (Iso.inv_hom_id _).symm)
  · intro h
    apply Center.ext
    change (Z.2.β U).hom ≫ (β_ U Z.1).hom = 𝟙 _
    rw [h, Iso.inv_hom_id]

end Sections

attribute [local instance] FusionCategory.center
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k (Center C)

/-- The positive section, described intrinsically as the centralizer of the reverse lifts. -/
def positiveClasses (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (C : Type*) [Category* C]
    [BraidedFusionCategory k C] : ClosedSimpleClasses k (Center C) :=
  centralizerClasses k (Set.range (reverseBraided (A := C)).obj)

/-- The negative section, described intrinsically as the centralizer of the forward lifts. -/
def negativeClasses (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (C : Type*) [Category* C]
    [BraidedFusionCategory k C] : ClosedSimpleClasses k (Center C) :=
  centralizerClasses k (Set.range (Center.ofBraided C).obj)

omit [Fintype (SimpleClass C)] in
theorem positiveClasses_property (Z : Center C) :
    (positiveClasses k C).property Z ↔ ∀ U, (Z.2.β U).hom = (β_ Z.1 U).hom := by
  rw [positiveClasses, centralizerClasses_property]
  exact ⟨fun h U => (centralizes_negative_iff Z U).mp (h _ ⟨U,rfl⟩),
    fun h _ ⟨U,e⟩ => e ▸ (centralizes_negative_iff Z U).mpr (h U)⟩

omit [Fintype (SimpleClass C)] in
theorem negativeClasses_property (Z : Center C) :
    (negativeClasses k C).property Z ↔ ∀ U, (Z.2.β U).hom = (β_ U Z.1).inv := by
  rw [negativeClasses, centralizerClasses_property]
  exact ⟨fun h U => (centralizes_positive_iff Z U).mp (h _ ⟨U,rfl⟩),
    fun h _ ⟨U,e⟩ => e ▸ (centralizes_positive_iff Z U).mpr (h U)⟩

end CatLib.FusionCenter
