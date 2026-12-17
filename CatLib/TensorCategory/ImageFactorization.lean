/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:07:50 +08:00
-/
module

public import CatLib.TensorCategory.SubquotientTensor
public import CatLib.TensorCategory.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact

/-! # Canonical dominant–full factorization of a tensor functor (EGNO §6.3)

Corestricting to the full subcategory of subquotients of values gives a
dominant functor. Both this corestriction and the inclusion are exact
tensor functors. The arguments here allow a locally finite target.
-/

@[expose] public section
noncomputable section
namespace CatLib.subquotientImage

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
local notation "P" => subquotientImage F

/-- Corestriction to the full subcategory of subquotients of values. -/
abbrev corestrict : C ⥤ (P).FullSubcategory :=
  (P).lift F fun X => (obj F X).property

/-- The canonical image factorization composes to the given functor definitionally. -/
def factorization : corestrict F ⋙ (P).ι ≅ F := Iso.refl _

section Monoidal
variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [(subquotientImage F).IsMonoidal]

instance corestrictMonoidal : (corestrict F).Monoidal :=
  monoidalLift (P) F fun X => (obj F X).property

end Monoidal

section Abelian
variable [Abelian C] [Abelian D] [F.Additive]

/-- The subobject in each subquotient presentation already lies in the image. -/
theorem dominant_corestrict : IsDominant (corestrict F) := by
  intro Y
  obtain ⟨X, h⟩ := Y.property
  exact ⟨X, (isSubquotientOf_iff F Y (obj F X)).mpr h⟩

end Abelian

section Exact
variable [Abelian C] [Abelian D] [Linear k D] [MonoidalCategory D]
  [F.Additive] [(subquotientImage F).IsMonoidal]

/-- The full inclusion is a tensor functor with identity comparison maps. -/
theorem isTensorFunctor_inclusion : IsTensorFunctor k (P).ι where
  exactSeq _ h := h.map_of_exact _

variable [Linear k C] [MonoidalCategory C] [F.Monoidal]

/-- The corestricted functor is exact since the inclusion reflects exactness. -/
theorem isTensorFunctor_corestrict [h : IsTensorFunctor k F] :
    IsTensorFunctor k (corestrict F) where
  map_smul := fun f a => (P).hom_ext (F.map_smul a f)
  exactSeq S hs := ShortExact.reflects_shortExact_of_faithful (P).ι (h.exactSeq S hs)

end Exact

section Tensor
variable [TensorCategory k C] [TensorCategory k D]
    [F.Additive] [F.Monoidal]

/-- The image is a tensor category over the original field, with the
ambient operations and the canonical scalar action on its unit. -/
@[instance_reducible] def tensorCategory : TensorCategory k (P).FullSubcategory := by
  letI := isMonoidal k F
  letI := (isTensorSubcategory k F).rigidCategory
  letI : IsMultitensorCategory k (P).FullSubcategory := {}
  letI : IsTensorCategory k (P).FullSubcategory := {
    unit_scalars := (bijective_algebraMap_end_map_iff k (P).ι (P).fullyFaithfulι
      (𝟙_ (P).FullSubcategory)).mp (IsTensorCategory.unit_scalars (k := k) (C := D)) }
  exact TensorCategory.ofExisting k _

end Tensor
end CatLib.subquotientImage
