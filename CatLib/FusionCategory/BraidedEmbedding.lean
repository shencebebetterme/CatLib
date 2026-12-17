/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:21:02 +08:00
-/
module

public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Fully faithful linear braided tensor functors

The image of a braided embedding `F : C → D` may be considered inside
any full monoidal subcategory of `D` containing every `F(X)`. Its essential
image there is the restriction of the original essential image.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

/-- A `k`-linear braided tensor embedding, including the actual inverse on Hom spaces. -/
structure LinearBraidedEmbedding (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] where
  F : C ⥤ D
  [additive : F.Additive]
  [linear : F.Linear k]
  [braided : F.Braided]
  ff : F.FullyFaithful

attribute [instance] LinearBraidedEmbedding.additive LinearBraidedEmbedding.linear
  LinearBraidedEmbedding.braided

namespace LinearBraidedEmbedding
variable {k : Type*} [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalCategory E] [BraidedCategory E]
  [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [Preadditive E] [Linear k E]

/-- The identity braided embedding. -/
abbrev id (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C] : LinearBraidedEmbedding k C C :=
  { F := 𝟭 C, ff := Functor.FullyFaithful.id C }

/-- Composition of braided embeddings. -/
abbrev trans (j : LinearBraidedEmbedding k C D) (i : LinearBraidedEmbedding k D E) :
    LinearBraidedEmbedding k C E := { F := j.F ⋙ i.F, ff := j.ff.comp i.ff }

variable (j : LinearBraidedEmbedding k C D)
  (P : ObjectProperty D) [P.IsMonoidal] (h : ∀ X, P (j.F.obj X))

/-- Restrict the target of a braided embedding to a full monoidal subcategory. -/
def restrict : LinearBraidedEmbedding k C P.FullSubcategory := by
  let L := P.lift j.F h
  letI : L.Monoidal := monoidalLift P j.F h
  letI : L.Braided := {
    braided := fun X Y => P.hom_ext (Functor.LaxBraided.braided (F := j.F) X Y) }
  exact { F := L
          additive := ⟨fun {_ _ _ _} => P.hom_ext j.F.map_add⟩
          linear := ⟨fun f c => P.hom_ext (j.F.map_smul c f)⟩
          ff := { preimage := fun f => j.ff.preimage f.hom
                  map_preimage := fun f => P.hom_ext (j.ff.map_preimage f.hom)
                  preimage_map := fun f => j.ff.preimage_map f } }

theorem restrict_essImage (Y : P.FullSubcategory) :
    (j.restrict P h).F.essImage Y ↔ j.F.essImage Y.obj := by
  constructor
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨X,⟨P.ι.mapIso e⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨X,⟨P.isoMk e⟩⟩

/-- A fully faithful braided functor detects the double-braiding identity. -/
theorem centralizes (X Y : C) :
    Centralizes (j.F.obj X) (j.F.obj Y) ↔ Centralizes X Y := by
  let := j.ff.faithful
  exact centralizes_map_iff j.F X Y

end LinearBraidedEmbedding

namespace LinearBraidedEmbedding

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  (j : LinearBraidedEmbedding k C D)

/-- An object belongs to `im(j)′` precisely when it centralizes every `j(X)`. -/
theorem centralizer_mem (W : D) :
    (FusionImage.classes k j.F j.ff).centralizer.property W ↔ ∀ X, Centralizes (j.F.obj X) W := by
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
  constructor
  · exact fun h X => (h _ ((FusionImage.property k j.F j.ff _).mpr
      (j.F.obj_mem_essImage X))).symm
  · intro h V hv
    obtain ⟨X,⟨e⟩⟩ := (FusionImage.property k j.F j.ff V).mp hv
    exact (h X).symm.of_mono_right e.inv

/-- The inclusion of `im(j)′` realizes the complementary essential image. -/
theorem centralizer_ι_essImage (W : D) :
    (FusionImage.classes k j.F j.ff).centralizer.property.ι.essImage W ↔
      ∀ X, Centralizes (j.F.obj X) W := by
  rw [← j.centralizer_mem]
  constructor
  · rintro ⟨U,⟨e⟩⟩
    exact (FusionImage.classes k j.F j.ff).centralizer.property.prop_of_iso e U.property
  · exact fun h => ⟨⟨W,h⟩,⟨Iso.refl _⟩⟩

end LinearBraidedEmbedding
end CatLib
