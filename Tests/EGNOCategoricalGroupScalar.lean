/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:59:34 +08:00
-/
import CatLib.CategoryTheory.Monoidal.CategoricalGroupScalar

/-! Check EGNO 2.11.5 with independent object and morphism universes. -/

open CatLib CategoryTheory MonoidalCategory

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (h : IsCategoricalGroup C) (s : Skeletal C) {X Y Z W : C}

example : CommGroup (Aut (𝟙_ C)) := inferInstance

example (p : X = Y) (f : X ⟶ Y) : h.homEquiv p (h.scalar s f) = f :=
  h.homEquiv_scalar s p f

example (p : X = Y) (a : Aut (𝟙_ C)) : h.scalar s (h.homEquiv p a) = a :=
  h.scalar_homEquiv s p a

example (f : X ⟶ X) (e : X ⊗ Y ≅ 𝟙_ C) :
    (h.scalar s f).asIso.hom = e.inv ≫ f ▷ Y ≫ e.hom := h.scalar_tensorInverse s f e

example (f : X ⟶ Y) (g : Z ⟶ W) :
    h.scalar s (f ⊗ₘ g) = h.scalar s f * h.action X (h.scalar s g) := by
  rw [h.scalar_tensorHom s, congrArg h.action (h.obj_eq s f)]

include s in
example : h.action (𝟙_ C) = 1 := h.action_one s

include s in
example (X Y : C) : h.action (X ⊗ Y) = h.action X * h.action Y := h.action_mul s X Y

#print axioms IsCategoricalGroup.unitAutCommGroup
#print axioms IsCategoricalGroup.homEquiv
#print axioms IsCategoricalGroup.scalar_injective
#print axioms IsCategoricalGroup.scalar_comp
#print axioms IsCategoricalGroup.scalar_iso_inv
#print axioms IsCategoricalGroup.scalar_eqToHom
#print axioms IsCategoricalGroup.scalar_whiskerRight
#print axioms IsCategoricalGroup.scalar_tensorInverse
#print axioms IsCategoricalGroup.scalar_whiskerLeft
#print axioms IsCategoricalGroup.scalar_tensorHom
#print axioms IsCategoricalGroup.action_one
#print axioms IsCategoricalGroup.action_mul
