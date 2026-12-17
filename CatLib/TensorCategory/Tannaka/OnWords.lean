/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:00:33 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.CoefficientStage
public import CatLib.CategoryTheory.Monoidal.FrobeniusTransformations

/-! # Tensor transformations on finite families

We retain naturality on the ambient category. Compatibility with the
tensor product is required only on words in the chosen family and its
duals. Such a transformation is invertible on every word.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [Category* D] [MonoidalCategory D] {F G H : C ⥤ D} [F.Monoidal] [G.Monoidal] [H.Monoidal]

/-- Tensor compatibility on words, with no condition on the other objects. -/
structure OnWords (s : Finset C) (a : F ⟶ G) : Prop where
  unit : ε F ≫ a.app (𝟙_ C) = ε G
  tensor : ∀ {X Y}, Word s X → Word s Y →
    μ F X Y ≫ a.app (X ⊗ Y) = (a.app X ⊗ₘ a.app Y) ≫ μ G X Y

namespace OnWords
variable {s t : Finset C} {a : F ⟶ G} {b : G ⟶ H}

theorem restrict (h : OnWords t a) (i : s ⊆ t) : OnWords s a where
  unit := h.unit
  tensor hx hy := h.tensor (hx.mono i) (hy.mono i)

theorem id (s : Finset C) (F : C ⥤ D) [F.Monoidal] : OnWords s (𝟙 F) where
  unit := by simp
  tensor _ _ := by simp

theorem comp (h : OnWords s a) (j : OnWords s b) : OnWords s (a ≫ b) where
  unit := by rw [NatTrans.comp_app, ← Category.assoc, h.unit, j.unit]
  tensor hx hy := by
    rw [NatTrans.comp_app, ← Category.assoc, h.tensor hx hy, Category.assoc, j.tensor hx hy,
      ← Category.assoc, tensorHom_comp_tensorHom, NatTrans.comp_app, NatTrans.comp_app]

theorem counit (h : OnWords s a) : a.app (𝟙_ C) ≫ η G = η F := by
  apply (cancel_epi (ε F)).mp
  rw [← Category.assoc, h.unit, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]

theorem cotensor (h : OnWords s a) {X Y} (hx : Word s X) (hy : Word s Y) :
    a.app (X ⊗ Y) ≫ δ G X Y = δ F X Y ≫ (a.app X ⊗ₘ a.app Y) := by
  apply (cancel_epi (μ F X Y)).mp
  rw [← Category.assoc, h.tensor hx hy, Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id, Functor.Monoidal.μ_δ_assoc]

/-- Naturality with respect to the cup and cap suffices for invertibility
on two paired letters. -/
theorem isIso_pair (h : OnWords s a) {X Y} [ExactPairing X Y]
    (hx : Word s X) (hy : Word s Y) : IsIso (a.app X) := by
  let := mapFrobeniusPairing F X Y
  let := mapFrobeniusPairing G X Y
  apply isIso_of_pairing_maps (a.app X) (a.app Y)
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ _ = ε G ≫ G.map (η_ X Y) ≫ δ G X Y
    rw [Category.assoc, Category.assoc, ← h.cotensor hx hy, a.naturality_assoc,
      ← Category.assoc, h.unit]
  · change _ ≫ μ G Y X ≫ G.map (ε_ X Y) ≫ η G = μ F Y X ≫ F.map (ε_ X Y) ≫ η F
    rw [← Category.assoc, ← h.tensor hy hx, Category.assoc, ← a.naturality_assoc, h.counit]

theorem isIso [BraidedCategory C] (h : OnWords s a) {X} (hx : Word s X) :
    IsIso (a.app X) := by
  induction hx with
  | letter hx =>
    obtain ⟨Y,hy,⟨p⟩⟩ := letters_paired s hx
    exact h.isIso_pair (.letter hx) hy
  | @tensor X Y hx hy ix iy =>
    have e : a.app (X ⊗ Y) = δ F X Y ≫ (a.app X ⊗ₘ a.app Y) ≫ μ G X Y := by
      rw [← h.tensor hx hy, Functor.Monoidal.δ_μ_assoc]
    rw [e]
    infer_instance

end OnWords

end CatLib.MatrixCoefficient.Mixed
