/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:12:23 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Cobar
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer

/-! # Relative injectivity and tensor cobar resolutions

For `u : 𝟙 ⟶ A`, take `T(X) = X ⊗ A` with point `ρ⁻¹ ≫ X ◁ u`.
A retraction of `u` contracts the complex. Relative injectivity of `A`
passes to `X ⊗ A` by moving a right dual of `X` across the Hom space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]

/-- Relative injectivity for `U` means extension across all `j` such that
`U.map j` is a split monomorphism. -/
def IsInjectiveRelativeTo (U : C ⥤ D) (A : C) : Prop :=
  ∀ ⦃P Q : C⦄ (j : P ⟶ Q) [IsSplitMono (U.map j)] (f : P ⟶ A), ∃ g, j ≫ g = f

variable [MonoidalCategory C] {U : C ⥤ D} {A : C}

/-- If `U` sends left translations of its split maps to split maps,
`Hom(P,X ⊗ A) ≃ Hom(Xᘁ ⊗ P,A)` transports relative injectivity. -/
theorem IsInjectiveRelativeTo.tensorLeft (h : IsInjectiveRelativeTo U A)
    (X : C) [HasRightDual X]
    (pres : ∀ ⦃P Q : C⦄ (j : P ⟶ Q) [IsSplitMono (U.map j)],
      IsSplitMono (U.map (Xᘁ ◁ j))) :
    IsInjectiveRelativeTo U (X ⊗ A) := by
  intro P Q j hj f
  let b := tensorLeftAdjunction X (Xᘁ)
  let := pres j
  obtain ⟨g, hg⟩ := h (Xᘁ ◁ j) ((b.homEquiv P A).symm f)
  refine ⟨b.homEquiv Q A g, ?_⟩
  rw [← b.homEquiv_naturality_left, show (MonoidalCategory.tensorLeft (Xᘁ)).map j ≫ g =
    (b.homEquiv P A).symm f from hg, Equiv.apply_symm_apply]

namespace Cobar
variable (u : 𝟙_ C ⟶ A)

/-- Insert the point `u` on the right of each object. -/
def point : 𝟭 C ⟶ tensorRight A :=
  (rightUnitorNatIso C).inv ≫ (tensoringRight C).map u

theorem point_app (X : C) : (point u).app X = (ρ_ X).inv ≫ X ◁ u := rfl

variable [Preadditive C] [MonoidalPreadditive C]

/-- A left inverse `r` for `u` gives contractions in all degrees. -/
def tensorSplitting (r : A ⟶ 𝟙_ C) (h : u ≫ r = 𝟙 _) :
    Splitting (point u) (𝟭 C) :=
  splitId ((tensoringRight C).map r ≫ (rightUnitorNatIso C).hom) (fun Y => by
    change ((ρ_ Y).inv ≫ Y ◁ u) ≫ Y ◁ r ≫ (ρ_ Y).hom = 𝟙 Y
    rw [Category.assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id])

end Cobar
end CatLib
