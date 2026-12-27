/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:23:47 +08:00
-/
module

public import CatLib.TwoCategory.Components
public import CatLib.TwoCategory.Condensation.Splitting
public import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Fully faithful arrows to simple objects

The unit of an adjunction is detected by postcomposition in the hom
category at the source. A split counit then makes the whiskering by the left
adjoint faithful, so an inclusion into a simple target is an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits

variable {B : Type*} [Bicategory B] {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X}

/-- Only the endomorphisms of the source have to be tested for full faithfulness. -/
theorem unit_isIso_of_postcomp_fullyFaithful (a : Bicategory.Adjunction f g)
    [(postcomp X f).Full] [(postcomp X f).Faithful] : IsIso a.unit := by
  apply isIso_of_yoneda_map_bijective
  intro t
  let E : (t ⟶ 𝟙 X) ≃ (t ⟶ f ≫ g) :=
    ((Functor.FullyFaithful.ofFullyFaithful (postcomp X f)).homEquiv.trans
      (Iso.homCongr (Iso.refl (t ≫ f)) (λ_ f))).trans a.homEquiv₂
  suffices (fun u : t ⟶ 𝟙 X => u ≫ a.unit) = E by rw [this]; exact E.bijective
  funext u
  change u ≫ a.unit = a.homEquiv₂ (𝟙 _ ≫ u ▷ f ≫ (λ_ f).hom)
  rw [Bicategory.Adjunction.homEquiv₂_apply]
  calc
    _ = 𝟙 _ ⊗≫ (u ▷ 𝟙 X ≫ 𝟙 X ◁ a.unit) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable [∀ X Y : B, Preadditive (X ⟶ Y)]

/-- Faithful postcomposition with a zero 1-cell forces the identity of its
source to vanish. -/
theorem isZero_id_of_isZero_postcomp [LocallyAdditive B] [(postcomp X f).Faithful]
    (hf : IsZero f) : IsZero (𝟙 X) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (postcomp X f).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp (hf.of_iso (λ_ f))

variable [LocallyAdditive B] [HasSchurDecomposition (Y ⟶ Y)]

/-- The triangle implies that whiskering the counit gives an isomorphism.
The split counit makes this whiskering faithful. -/
theorem counit_isIso_of_unit_isIso [SimpleObject Y]
    (a : Bicategory.Adjunction f g) (hf : ¬ IsZero f) [IsIso a.unit] : IsIso a.counit := by
  let := HasSchurDecomposition.isSplitEpi_of_nonzero (a.counit_ne_zero hf)
  let c : Condensation X Y := ⟨f,g,⟨section_ a.counit, a.counit, IsSplitEpi.id _⟩⟩
  have h : IsIso (leftZigzag a.unit a.counit) := by rw [a.left_triangle]; infer_instance
  have m : Mono (f ◁ a.counit) := by
    have t : IsIso (f ◁ a.counit) := by
      simpa only [leftZigzag, bicategoricalComp, isIso_comp_left_iff] using h
    infer_instance
  let : Mono a.counit := ⟨fun _ _ eq => c.whiskerLeft_injective
    ((cancel_mono (f ◁ a.counit)).mp (by rw [← whiskerLeft_comp, ← whiskerLeft_comp, eq]))⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- A nonzero fully faithful left adjoint with simple target exhibits
an equivalence with its source. -/
def equivalenceOfInclusion [SimpleObject Y] [(postcomp X f).Full] [(postcomp X f).Faithful]
    (a : Bicategory.Adjunction f g) (hf : ¬ IsZero f) : Bicategory.Equivalence X Y := by
  let := unit_isIso_of_postcomp_fullyFaithful a
  let := counit_isIso_of_unit_isIso a hf
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (asIso a.unit) (asIso a.counit)

end CatLib.TwoCategory
