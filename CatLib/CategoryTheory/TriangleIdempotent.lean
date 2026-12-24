/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:28:41 +08:00
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-! # Splitting a projector on an extension

A morphism of distinguished triangles with idempotent components
can be split on the middle term whenever it splits on the two ends.
Completing the inclusion and projection squares gives a pair of maps
whose composites have square-zero errors. A linear correction to the
projection then gives a genuine splitting.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Category Preadditive Limits Pretriangulated

variable {C : Type*} [Category* C]

/-- Objectwise idempotent completeness. Each projector on `X` has an
image in the original category, with inclusion `i` and retraction `r`. -/
def SplitsIdempotentsAt (X : C) : Prop :=
  ∀ (p : X ⟶ X), p ≫ p = p → ∃ (Y : C) (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = p

namespace SplitsIdempotentsAt

/-- Factor a projector using a fully faithful inclusion `F` and a
presentation `F.obj X ≅ Y`. -/
theorem of_fullyFaithful {D : Type*} [Category* D] (F : D ⥤ C)
    [F.Full] [F.Faithful] {X : D} {Y : C} (e : F.obj X ≅ Y)
    (h : SplitsIdempotentsAt X) : SplitsIdempotentsAt Y := by
  intro p hp
  let q := F.preimage (e.hom ≫ p ≫ e.inv)
  have hq : F.map q = e.hom ≫ p ≫ e.inv := F.map_preimage _
  obtain ⟨Z, i, r, hir, hri⟩ := h q (F.map_injective (by
    rw [F.map_comp, hq, assoc, assoc, e.inv_hom_id_assoc, ← assoc p, hp]))
  refine ⟨F.obj Z, F.map i ≫ e.hom, e.inv ≫ F.map r, ?_, ?_⟩
  · rw [assoc, e.hom_inv_id_assoc, ← F.map_comp, hir, F.map_id]
  · rw [assoc, ← F.map_comp_assoc, hri, hq, assoc, e.inv_hom_id_assoc, assoc,
      e.inv_hom_id, comp_id]

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The ideal of triangle maps supported on the middle object is
square-zero. Both maps in the composite vanish on the adjacent arrows. -/
theorem square_zero {T : Triangle C} (hT : T ∈ distTriang C)
    (u : T.obj₂ ⟶ T.obj₂) (h₁ : T.mor₁ ≫ u = 0) (h₂ : u ≫ T.mor₂ = 0) :
    u ≫ u = 0 := by
  obtain ⟨v, hv⟩ := T.yoneda_exact₂ hT u h₁
  calc
    u ≫ u = u ≫ T.mor₂ ≫ v := congrArg (u ≫ ·) hv
    _ = 0 := by rw [← assoc, h₂, zero_comp]

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
private theorem correct {X Y : C} (p : X ⟶ X) (hp : p ≫ p = p)
    (a : Y ⟶ X) (b : X ⟶ Y) (ha : a ≫ p = a) (hb : p ≫ b = b)
    (hX : (p - b ≫ a) ≫ (p - b ≫ a) = 0)
    (hY : (𝟙 Y - a ≫ b) ≫ (𝟙 Y - a ≫ b) = 0) :
    ∃ (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = p := by
  refine ⟨a, b + (b - b ≫ a ≫ b), ?_, ?_⟩
  · simp only [sub_comp, comp_sub, assoc, id_comp, comp_id] at hY
    rw [comp_add, comp_sub]
    symm
    exact sub_eq_zero.mp (by rw [← hY]; abel)
  · simp only [sub_comp, comp_sub, assoc, hp, ha, reassoc_of% hb] at hX
    rw [add_comp, sub_comp, assoc, assoc]
    symm
    exact sub_eq_zero.mp (by rw [← hX]; abel)

set_option backward.defeqAttrib.useBackward true in
/-- If the outside projectors split, so does the middle one.
The splitting object lies in a distinguished triangle on the two
outside images, with connecting map `i₃ ≫ T.mor₃ ≫ r₁⟦1⟧'`. -/
theorem split_middle {T : Triangle C} (hT : T ∈ distTriang C)
    (p : T ⟶ T) (hp : p.hom₂ ≫ p.hom₂ = p.hom₂)
    {X Z : C} (i₁ : X ⟶ T.obj₁) (r₁ : T.obj₁ ⟶ X)
    (i₃ : Z ⟶ T.obj₃) (r₃ : T.obj₃ ⟶ Z)
    (hi₁ : i₁ ≫ r₁ = 𝟙 X) (hr₁ : r₁ ≫ i₁ = p.hom₁)
    (hi₃ : i₃ ≫ r₃ = 𝟙 Z) (hr₃ : r₃ ≫ i₃ = p.hom₃) :
    ∃ (Y : C) (i : Y ⟶ T.obj₂) (r : T.obj₂ ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = p.hom₂ ∧
      ∃ (f : X ⟶ Y) (g : Y ⟶ Z),
        Triangle.mk f g (i₃ ≫ T.mor₃ ≫ r₁⟦(1 : ℤ)⟧') ∈ distTriang C := by
  obtain ⟨Y, f, g, hU⟩ := distinguished_cocone_triangle₂ (i₃ ≫ T.mor₃ ≫ r₁⟦(1 : ℤ)⟧')
  obtain ⟨a, fa, ag⟩ := complete_distinguished_triangle_morphism₂ _ _ hU hT i₁ i₃ (by
    dsimp
    rw [assoc, assoc, ← Functor.map_comp, hr₁, p.comm₃, ← hr₃,
      ← assoc i₃, ← assoc i₃, hi₃, id_comp])
  obtain ⟨b, fb, bg⟩ := complete_distinguished_triangle_morphism₂ _ _ hT hU r₁ r₃ (by
    dsimp
    rw [← assoc r₃, hr₃, ← assoc p.hom₃, ← p.comm₃, assoc, ← Functor.map_comp,
      ← hr₁, assoc, hi₁, comp_id])
  dsimp at a b fa ag fb bg
  have af : f ≫ a ≫ p.hom₂ = i₁ ≫ T.mor₁ := by
    rw [← assoc, fa, assoc, p.comm₁, ← hr₁, ← assoc, ← assoc, hi₁, id_comp]
  have ga : (a ≫ p.hom₂) ≫ T.mor₂ = g ≫ i₃ := by
    rw [assoc, ← p.comm₂, ← reassoc_of% ag, ← hr₃, ← assoc i₃, hi₃, id_comp]
  have bf : T.mor₁ ≫ p.hom₂ ≫ b = r₁ ≫ f := by
    rw [p.comm₁_assoc, fb, ← hr₁, assoc, ← assoc i₁, hi₁, id_comp]
  have gb : (p.hom₂ ≫ b) ≫ g = T.mor₂ ≫ r₃ := by
    rw [assoc, ← bg, ← assoc, ← p.comm₂, assoc, ← hr₃, assoc, hi₃, comp_id]
  obtain ⟨i, r, hir, hri⟩ := correct p.hom₂ hp (a ≫ p.hom₂) (p.hom₂ ≫ b)
    (by rw [assoc, hp]) (by rw [reassoc_of% hp])
    (square_zero hT _ (by
      rw [comp_sub, p.comm₁, ← assoc, bf, assoc, af, ← assoc, hr₁, sub_self]) (by
      rw [sub_comp, assoc, ga, ← assoc, gb, assoc, hr₃, p.comm₂, sub_self]))
    (square_zero hU _ (by
      dsimp
      rw [comp_sub, comp_id, ← assoc, af, assoc, bf, ← assoc, hi₁, id_comp, sub_self]) (by
      dsimp
      rw [sub_comp, id_comp, assoc, gb, ← assoc, ga, assoc, hi₃, comp_id, sub_self]))
  exact ⟨Y, i, r, hir, hri, f, g, hU⟩

end SplitsIdempotentsAt
end CatLib
