/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:58:30 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.MugerLattice
public import CatLib.FusionCategory.SubcategoryPreimage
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
section
variable {k : Type*} [Field k] {C : Type*} [Category* C]
  [FusionCategory k C] [IsFusionCategory k (Center C)]
/-- Use the center's given fusion laws, in any characteristic. -/
@[instance_reducible] def fusionOfCenter : FusionCategory k (Center C) :=
  FusionCategory.ofExisting k (Center C)

attribute [local instance] fusionOfCenter

/-- The canonical braiding on a fusion center requires no braiding on the source. -/
@[instance_reducible] def braidedOfCenter : BraidedFusionCategory k (Center C) :=
  BraidedFusionCategory.ofExisting k (Center C)

/-- A central simple belongs to the inverse image when all the simple constituents
of its underlying object belong to the fusion subcategory. -/
def underlyingClasses (S : ClosedSimpleClasses k C) : ClosedSimpleClasses k (Center C) :=
  S.comapTensor (Center.forget C)

theorem underlyingClasses_property (S : ClosedSimpleClasses k C) (Z : Center C) :
    (underlyingClasses S).property Z ↔ S.property Z.1 :=
  S.comapTensor_property (Center.forget C) Z

end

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

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [IsFusionCategory k (Center C)]
attribute [local instance] fusionOfCenter braidedOfCenter

/-- The positive section, described intrinsically as the centralizer of the reverse lifts. -/
def positiveClasses (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [BraidedFusionCategory k C] [IsFusionCategory k (Center C)] : ClosedSimpleClasses k (Center C) :=
  centralizerClasses k (Set.range (reverseBraided (A := C)).obj)

/-- The negative section, described intrinsically as the centralizer of the forward lifts. -/
def negativeClasses (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [BraidedFusionCategory k C] [IsFusionCategory k (Center C)] : ClosedSimpleClasses k (Center C) :=
  centralizerClasses k (Set.range (Center.ofBraided C).obj)

theorem positiveClasses_property (Z : Center C) :
    (positiveClasses k C).property Z ↔ ∀ U, (Z.2.β U).hom = (β_ Z.1 U).hom := by
  rw [positiveClasses, centralizerClasses_property]
  exact ⟨fun h U => (centralizes_negative_iff Z U).mp (h _ ⟨U,rfl⟩),
    fun h _ ⟨U,e⟩ => e ▸ (centralizes_negative_iff Z U).mpr (h U)⟩

theorem negativeClasses_property (Z : Center C) :
    (negativeClasses k C).property Z ↔ ∀ U, (Z.2.β U).hom = (β_ U Z.1).inv := by
  rw [negativeClasses, centralizerClasses_property]
  exact ⟨fun h U => (centralizes_positive_iff Z U).mp (h _ ⟨U,rfl⟩),
    fun h _ ⟨U,e⟩ => e ▸ (centralizes_positive_iff Z U).mpr (h U)⟩

end CatLib.FusionCenter
