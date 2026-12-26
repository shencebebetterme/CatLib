/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:27:40 +08:00
-/
module

public import CatLib.TwoCategory.Resolution
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-! # Fully faithful inclusions into direct sums of objects

Postcomposition with a summand inclusion has an explicit inverse on
2-cells. Projection onto the same component recovers a 2-cell and all
other projections land in zero objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.DirectSum
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)]
    {ι : Type*} {D : ι → B} {P Z : B} (p : DirectSum D P) (i : ι)

/-- The coordinate projection retracts its inclusion naturally. -/
def diagonalIso (t : Z ⟶ D i) : (t ≫ p.ι₀ i) ≫ p.π i ≅ t :=
  α_ _ _ _ ≪≫ (t ◁ᵢ p.diagonal i) ≪≫ ρ_ t

omit [∀ X Y : B, Preadditive (X ⟶ Y)] in
theorem diagonalIso_naturality {t s : Z ⟶ D i} (u : t ⟶ s) :
    (u ▷ p.ι₀ i) ▷ p.π i ≫ (p.diagonalIso i s).hom = (p.diagonalIso i t).hom ≫ u := by
  simp only [diagonalIso, Iso.trans_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (u ▷ (p.ι₀ i ≫ p.π i) ≫ s ◁ (p.diagonal i).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Every projection except the chosen one vanishes on the image. -/
theorem isZero_offDiagonal [LocallyAdditive B] (t : Z ⟶ D i) {j : ι} (h : i ≠ j) :
    IsZero ((t ≫ p.ι₀ i) ≫ p.π j) :=
  ((precomp (D j) t).map_isZero (p.offDiagonal i j h)).of_iso (α_ _ _ _)

/-- Each inclusion is representably fully faithful, even when the family is infinite. -/
def inclusionFullyFaithful [LocallyAdditive B] (Z : B) :
    (postcomp Z (p.ι₀ i)).FullyFaithful where
  preimage {t s} u :=
    (p.diagonalIso i t).inv ≫ u ▷ p.π i ≫ (p.diagonalIso i s).hom
  map_preimage {t s} u := by
    apply p.toProductCone.hom_ext
    intro j
    by_cases h : i = j
    · subst j
      apply (cancel_mono (p.diagonalIso i s).hom).mp
      rw [show ∀ v : t ⟶ s, (postcomp Z (p.ι₀ i)).map v = v ▷ p.ι₀ i from fun _ => rfl,
        p.diagonalIso_naturality, Iso.hom_inv_id_assoc]
    · exact (p.isZero_offDiagonal i t h).eq_of_src _ _
  preimage_map {t s} u := by
    change (p.diagonalIso i t).inv ≫ (u ▷ p.ι₀ i) ▷ p.π i ≫ (p.diagonalIso i s).hom = u
    rw [p.diagonalIso_naturality, Iso.inv_hom_id_assoc]

theorem isZero_id_of_isEmpty [IsEmpty ι] (p : DirectSum D P) : IsZero (𝟙 P) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  exact p.toProductCone.hom_ext fun j => isEmptyElim j

end CatLib.TwoCategory.DirectSum
