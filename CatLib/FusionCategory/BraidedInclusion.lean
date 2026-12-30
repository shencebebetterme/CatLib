/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:04:42 +08:00
-/
module

public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.FusionCategory.MugerLattice

/-
Adapted from CatLib.FusionCategory.SuperWitt.Simple.Complement.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:07:06 +08:00
-/

/-! # Braided inclusions between full fusion subcategories

For `T ≤ S` the essential image of the inclusion `T ⊆ S` is given by
the original object property. Its centralizer in `S` is the intersection
of `S` with the ambient centralizer of `T`.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable {S T : ClosedSimpleClasses k C}

/-- The inclusion into the ambient category with its braided tensor structure. -/
def braidedEmbedding (S : Sub) : LinearBraidedEmbedding k S.Category C := by
  let := BraidedFusionCategory.ofExisting k S.Category
  exact { F := S.property.ι, ff := S.property.fullyFaithfulι }

theorem braidedEmbedding_mem (S : Sub) (W : C) :
    S.braidedEmbedding.F.essImage W ↔ S.property W := by
  constructor
  · rintro ⟨V,⟨e⟩⟩
    exact S.property.prop_of_iso e V.property
  · exact fun h => ⟨⟨W,h⟩,⟨Iso.refl W⟩⟩

/-- The inclusion into a larger fusion subcategory. -/
def braidedInclusion (l : T ≤ S) : LinearBraidedEmbedding k T.Category S.Category :=
  T.braidedEmbedding.restrict S.property (fun V => (property_le_iff ..).mpr l _ V.property)

theorem braidedInclusion_mem (l : T ≤ S) (W : S.Category) :
    (braidedInclusion l).F.essImage W ↔ T.property W.obj :=
  (T.braidedEmbedding.restrict_essImage S.property
    (fun V => (property_le_iff ..).mpr l _ V.property) W).trans (T.braidedEmbedding_mem W.obj)

theorem braidedInclusion_centralizer (l : T ≤ S) (W : S.Category) :
    (braidedInclusion (show S ⊓ T.centralizer ≤ S from inf_le_left)).F.essImage W ↔
    ∀ V, Centralizes ((braidedInclusion l).F.obj V) W := by
  rw [braidedInclusion_mem,property_inf,centralizer,centralizerClasses_property]
  constructor
  · exact fun h V => (centralizes_map_iff S.property.ι _ _).mp (h.2 V.obj V.property).symm
  exact fun h => ⟨W.property,fun V hv =>
    ((centralizes_map_iff S.property.ι _ _).mpr (h ⟨V,hv⟩)).symm⟩

/-- The top full subcategory recovers the original braided fusion category. -/
def topBraidedEquivalence (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] :
    LinearBraidedEquivalence k (⊤ : ClosedSimpleClasses k C).Category C := by
  let T : ClosedSimpleClasses k C := ⊤
  have all : T.property = ⊤ := property_top
  let j := T.braidedEmbedding
  let := j.ff.full
  let := j.ff.faithful
  let : j.F.EssSurj := ⟨fun W => (T.braidedEmbedding_mem W).mpr (by rw [all]; trivial)⟩
  let : j.F.IsEquivalence := {}
  exact { equiv := j.F.asEquivalence, braided := j.braided, additive := j.additive, linear := j.linear }

end CatLib.ClosedSimpleClasses
