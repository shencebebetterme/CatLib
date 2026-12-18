/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:59:40 +08:00
-/
module

public import CatLib.FusionCategory.Composition.SimpleGroup
public import CatLib.Models.FiniteGroupRepresentations.SymmetricUniqueness
public import CatLib.CategoryTheory.Monoidal.SumOfUnits

/-! # Simple Tannakian images and their presenting groups -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
variable {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] {L : Type u} [Group L] [Fintype L]
local instance nonzero (k G : Type u) [Field k] [CharZero k] [Group G] [Fintype G] :
    NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

variable (j : LinearBraidedEmbedding k (FDRep k G) C) (i : LinearBraidedEmbedding k (FDRep k L) C)

abbrev image : ClosedSimpleClasses k C := FusionImage.classes k j.F j.ff

omit [Fintype (SimpleClass C)] in
theorem image_mem (X : FDRep k G) : (image j).property (j.F.obj X) :=
  (FusionImage.property k j.F j.ff _).mpr (j.F.obj_mem_essImage _)

theorem image_dim : (image j).fpDim = (Nat.card G : ℝ) := by
  let := SimpleClass.fintype k (FDRep k G)
  rw [image,FusionImage.fpDim,globalFPDim]

omit [Fintype (SimpleClass C)] in
theorem image_even : (image j).Tannakian := by
  apply tannakian_image j
  exact (isTannakian_iff_exists_fdRep k _).mpr
    ⟨G,inferInstance,inferInstance,⟨LinearBraidedEquivalence.refl⟩⟩

def presentation (S : ClosedSimpleClasses k C) (eq : image j = S) :
    LinearBraidedEquivalence k S.Category (FDRep k G) := by
  subst S
  let J := j.restrict _ (image_mem j)
  let := J.ff.full
  let := J.ff.faithful
  let : J.F.EssSurj := ⟨fun Y => (j.restrict_essImage _ _ _).mpr
    ((FusionImage.property k j.F j.ff _).mp Y.property)⟩
  let : J.F.IsEquivalence := {}
  exact (show LinearBraidedEquivalence k (FDRep k G) (image j).Category from
    { equiv := J.F.asEquivalence, braided := J.braided, additive := J.additive, linear := J.linear }).symm

theorem same_group (eq : image j = image i) : Nonempty (G ≃* L) :=
  Tannaka.group_unique (presentation j _ eq).equiv (presentation i _ rfl).equiv

variable [IsSimpleGroup G]
theorem image_atom : IsAtom (image j) := by
  refine ⟨fun h => ?_,fun {T} lt => ?_⟩
  · have e := image_dim j
    rw [h,bottom_eq_trivial,fpDim_trivial] at e
    exact (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial G)).ne (by exact_mod_cast e)
  let := j.ff.faithful
  let := Semisimple.isRightAdjoint k j.F (IsMultifusionCategory.semisimple (k := k))
  let := SimpleClass.fintype k (FDRep k G)
  rcases simple_subcategories (T.comapTensor j.F) with zero | all
  · apply le_bot_iff.mp
    apply (property_le_iff ..).mp
    intro X hx
    obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k j.F j.ff _).mp
      ((property_le_iff ..).mpr lt.le _ hx)
    have hv := (T.comapTensor_property j.F V).mpr (T.property.prop_of_iso e.symm hx)
    rw [zero,bottom_eq_trivial,trivial_property] at hv
    rw [bottom_eq_trivial]
    apply (trivial k).property.prop_of_iso e
    exact (trivial_property _).mpr (hv.map j.F)
  · exfalso
    apply lt.not_ge
    apply (property_le_iff ..).mp
    intro X hx
    obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k j.F j.ff _).mp hx
    exact T.property.prop_of_iso e ((T.comapTensor_property j.F V).mp
      (by rw [all,property_top]; trivial))

end CatLib.FusionSeries
