/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.FusionCategory.BraidedEmbedding

/-! # Markings of the Müger center

A fully faithful braided embedding identifies its domain with the whole Müger
center precisely when its image is the class of transparent objects. Neither
the base nor the ambient category has to come with duals.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-- A presentation of the Müger center of a braided category by a specified base. -/
structure MugerCenterEmbedding (k : Type*) [Field k] (E C : Type*) [Category* E] [Category* C]
    [MonoidalCategory E] [BraidedCategory E] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive E] [Linear k E] [Preadditive C] [Linear k C] extends LinearBraidedEmbedding k E C where
  transparent : ∀ W, F.essImage W ↔ ∀ V, Centralizes W V

/-- The identity marking of a symmetric category. -/
abbrev MugerCenterEmbedding.id (k : Type*) [Field k] (E : Type*) [Category* E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] : MugerCenterEmbedding k E E :=
  { LinearBraidedEmbedding.id k E with
    transparent := fun X => ⟨fun _ => SymmetricCategory.symmetry X, fun _ => ⟨X, ⟨Iso.refl X⟩⟩⟩ }

namespace MugerCenterEmbedding
variable {k E C : Type*} [Field k] [Category* E] [Category* C]
    [MonoidalCategory E] [BraidedCategory E] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive E] [Linear k E] [Preadditive C] [Linear k C]

theorem essImage_eq (s : MugerCenterEmbedding k E C) : s.F.essImage = mugerCenter C :=
  funext fun W => propext ((s.transparent W).trans mugerCenter_iff.symm)

/-- A specified embedding identifies its domain with the whole
Müger center, including the zero object and nonsimple sums. -/
def equivalence (s : MugerCenterEmbedding k E C) :
    LinearBraidedEquivalence k E (CatLib.mugerCenter C).FullSubcategory := by
  let P := CatLib.mugerCenter C
  have h (X) : P (s.F.obj X) :=
    mugerCenter_iff.mpr ((s.transparent _).mp (s.F.obj_mem_essImage X))
  let j := s.toLinearBraidedEmbedding.restrict P h
  let := j.ff.full
  let := j.ff.faithful
  have : j.F.EssSurj := ⟨fun W =>
    (s.toLinearBraidedEmbedding.restrict_essImage P h W).mpr
      ((s.transparent W.obj).mpr (mugerCenter_iff.mp W.property))⟩
  let : j.F.IsEquivalence := {}
  exact { equiv := j.F.asEquivalence, additive := j.additive, linear := j.linear,
          braided := j.braided }

/-- Compose the equivalence with the full inclusion, retaining the marking. -/
def ofEquivalence (a : LinearBraidedEquivalence k E (mugerCenter C).FullSubcategory) :
    MugerCenterEmbedding k E C := by
  let P := mugerCenter C
  let F := a.equiv.functor
  let j : LinearBraidedEmbedding k E C :=
    { F := F ⋙ P.ι, ff := a.equiv.fullyFaithfulFunctor.comp P.fullyFaithfulι }
  refine { j with transparent := fun W => ?_ }
  constructor
  · rintro ⟨V,⟨t⟩⟩ Z
    exact ((mugerCenter_iff.mp (F.obj V).property Z).symm.of_mono_right t.inv).symm
  · intro h
    let X : P.FullSubcategory := ⟨W,mugerCenter_iff.mpr h⟩
    exact ⟨F.objPreimage X,⟨P.ι.mapIso (F.objObjPreimageIso X)⟩⟩

theorem nonempty_iff :
    Nonempty (MugerCenterEmbedding k E C) ↔
      TensorCategory.IsBraidedEquivalent k (mugerCenter C).FullSubcategory E := by
  rw [TensorCategory.isBraidedEquivalent_iff_nonempty]
  exact ⟨fun ⟨s⟩ => ⟨s.equivalence.symm⟩, fun ⟨e⟩ => ⟨ofEquivalence e.symm⟩⟩

end MugerCenterEmbedding
end CatLib
