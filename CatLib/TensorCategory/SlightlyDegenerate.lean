/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.FusionCategory.SuperWitt.Basic

/-! # Specifying the Müger center of a slightly degenerate braided category

In characteristic zero a marking of the super center gives the equivalence with
parity representations. Its inverse reconstructs a marking. No rigidity or
finiteness assumptions on the ambient category enter this argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- A specified embedding identifies its domain with the whole
Müger center, including the zero object and nonsimple sums. -/
def equivalence (s : SuperCenter k C) :
    LinearBraidedEquivalence k (SVec k) (CatLib.mugerCenter C).FullSubcategory := by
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

/-- A category is slightly degenerate if and only if its Müger center is
braided equivalent to super vector spaces. -/
theorem slightlyDegenerate_iff :
    IsSlightlyDegenerate k C ↔
      TensorCategory.IsBraidedEquivalent k (mugerCenter C).FullSubcategory (SVec k) := by
  rw [TensorCategory.isBraidedEquivalent_iff_nonempty]
  let P := mugerCenter C
  constructor
  · rintro ⟨s⟩
    exact ⟨s.equivalence.symm⟩
  · rintro ⟨e⟩
    let a := e.symm
    let F := a.equiv.functor
    let j : LinearBraidedEmbedding k (SVec k) C :=
      { F := F ⋙ P.ι, ff := a.equiv.fullyFaithfulFunctor.comp P.fullyFaithfulι }
    refine ⟨{ j with transparent := fun W => ?_ }⟩
    constructor
    · rintro ⟨V,⟨t⟩⟩ Z
      exact ((mugerCenter_iff.mp (F.obj V).property Z).symm.of_mono_right t.inv).symm
    · intro h
      let X : P.FullSubcategory := ⟨W,mugerCenter_iff.mpr h⟩
      exact ⟨F.objPreimage X,⟨P.ι.mapIso (F.objObjPreimageIso X)⟩⟩

end CatLib.SuperCenter
