/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:46:04 +08:00
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

/-! # Direct summands of distinguished triangles

In a pretriangulated category every retract of a distinguished triangle
is distinguished. The proof compares with a cone of the first arrow.
For a retract, an endomorphism fixed on the first two vertices extends
by the identity on the complement. The triangle five lemma therefore
still applies.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Category Preadditive Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C]

/-- Extend an endomorphism `p` of a retract by the identity on the
complement. Invertibility of the extension implies invertibility of `p`. -/
theorem isIso_of_isIso_extension {X Y : C} (e : Retract X Y) (p : X ⟶ X)
    (h : IsIso (𝟙 Y + e.r ≫ (p - 𝟙 X) ≫ e.i)) : IsIso p := by
  let q := 𝟙 Y + e.r ≫ (p - 𝟙 X) ≫ e.i
  have h₁ : p ≫ e.i = e.i ≫ q := by
    simp only [q, comp_add, comp_id, e.retract_assoc, sub_comp, id_comp]
    abel
  have h₂ : e.r ≫ p = q ≫ e.r := by
    simp only [q, add_comp, id_comp, assoc, e.retract, comp_id, comp_sub]
    abel
  refine ⟨e.i ≫ inv q ≫ e.r, ?_, ?_⟩
  · rw [← assoc, h₁, assoc, IsIso.hom_inv_id_assoc, e.retract]
  · rw [assoc, assoc, h₂, IsIso.inv_hom_id_assoc, e.retract]

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {T S : Triangle C}

/-- An endomorphism of a retract triangle which is the identity on
its first two vertices is invertible. -/
theorem triangleRetract_isIso (r : Retract T S) (hS : S ∈ distTriang C) (p : T ⟶ T)
    (h₁ : p.hom₁ = 𝟙 _) (h₂ : p.hom₂ = 𝟙 _) : IsIso p := by
  let q : S ⟶ S := 𝟙 S + r.r ≫ (p - 𝟙 T) ≫ r.i
  have a : IsIso q.hom₁ := by
    change IsIso (𝟙 _ + r.r.hom₁ ≫ (p.hom₁ - 𝟙 _) ≫ r.i.hom₁)
    simp [h₁]
    infer_instance
  have b : IsIso q.hom₂ := by
    change IsIso (𝟙 _ + r.r.hom₂ ≫ (p.hom₂ - 𝟙 _) ≫ r.i.hom₂)
    simp [h₂]
    infer_instance
  exact isIso_of_isIso_extension r p
    (Triangle.isIso_of_isIsos q a b (isIso₃_of_isIso₁₂ q hS hS a b))

set_option backward.defeqAttrib.useBackward true in
/-- A retract in the category of triangles inherits distinguishedness.
This needs neither octahedra nor idempotent completeness. -/
theorem distinguished_of_retract (r : Retract T S) (hS : S ∈ distTriang C) :
    T ∈ distTriang C := by
  obtain ⟨Z, g, h, hU⟩ := distinguished_cocone_triangle T.mor₁
  let U := Triangle.mk T.mor₁ g h
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism _ _ hS hU
    r.r.hom₁ r.r.hom₂ r.r.comm₁
  obtain ⟨b, hb, hb'⟩ := complete_distinguished_triangle_morphism _ _ hU hS
    r.i.hom₁ r.i.hom₂ r.i.comm₁
  let i : T ⟶ U := r.i ≫ Triangle.homMk S U r.r.hom₁ r.r.hom₂ a r.r.comm₁ ha ha'
  let j : U ⟶ T := Triangle.homMk U S r.i.hom₁ r.i.hom₂ b r.i.comm₁ hb hb' ≫ r.r
  have e₁ : r.i.hom₁ ≫ r.r.hom₁ = 𝟙 _ := congrArg TriangleMorphism.hom₁ r.retract
  have e₂ : r.i.hom₂ ≫ r.r.hom₂ = 𝟙 _ := congrArg TriangleMorphism.hom₂ r.retract
  have hi : IsIso (i ≫ j) := triangleRetract_isIso r hS _
    (by change (r.i.hom₁ ≫ r.r.hom₁) ≫ r.i.hom₁ ≫ r.r.hom₁ = _; rw [e₁, id_comp])
    (by change (r.i.hom₂ ≫ r.r.hom₂) ≫ r.i.hom₂ ≫ r.r.hom₂ = _; rw [e₂, id_comp])
  have hj : IsIso (j ≫ i) := triangleRetract_isIso (Retract.refl U) hU _
    (by change (r.i.hom₁ ≫ r.r.hom₁) ≫ r.i.hom₁ ≫ r.r.hom₁ = 𝟙 T.obj₁; rw [e₁, id_comp])
    (by change (r.i.hom₂ ≫ r.r.hom₂) ≫ r.i.hom₂ ≫ r.r.hom₂ = 𝟙 T.obj₂; rw [e₂, id_comp])
  have : Mono i := mono_of_mono i j
  have : IsIso i := by
    refine ⟨inv (j ≫ i) ≫ j, ?_, by rw [assoc, IsIso.inv_hom_id]⟩
    apply (cancel_mono i).mp
    rw [assoc i _ i, assoc (inv (j ≫ i)) j i, IsIso.inv_hom_id, comp_id, id_comp]
  exact isomorphic_distinguished U hU _ (asIso i)

end CatLib
