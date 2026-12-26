/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.TensorCategory.Center.Fusion

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-!
# Centralizing objects of the centre with isomorphic underlying objects

Let `V` and `V'` be objects of the Drinfeld centre with isomorphic underlying objects, and so `W`
and `W'`. If `V` centralizes `W` and `W'`, and `V'` centralizes `W`, then `V'` centralizes `W'`:
`CatLib.TensorCategory.Center.centralize_of_forget_iso`. For each of these conditions says that the
half-braiding of the first object is the inverse of that of the second.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CatLib.TensorCategory.Center
open CategoryTheory.Center

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

/-- The half-braidings of objects that centralize each other are inverse. -/
theorem halfBraiding_comp_halfBraiding {V W : Center F} (h : Centralizes V W) :
    (V.2.β W.1).hom ≫ (W.2.β V.1).hom = 𝟙 _ :=
  congrArg (Center.forget F).map h

/-- **Three centralizing pairs give the fourth.** -/
theorem centralize_of_forget_iso {V V' W W' : Center F}
    (i : V.1 ≅ V'.1) (k : W.1 ≅ W'.1)
    (h : Centralizes V W) (h₁ : Centralizes V W') (h₂ : Centralizes V' W) : Centralizes V' W' := by
  let U := fun Z : Center F => Z.1
  have e₁ : i.hom ▷ U W ≫ (V'.2.β (U W)).hom =
      (V.2.β (U W)).hom ≫ U W ◁ i.hom := by
    rw [← cancel_epi (W.2.β (U V)).hom, ← W.2.naturality_assoc i.hom,
      halfBraiding_comp_halfBraiding h₂.symm, reassoc_of% halfBraiding_comp_halfBraiding h.symm,
      Category.comp_id]
  have e₂ : i.hom ▷ U W' ≫ (V'.2.β (U W')).hom =
      (V.2.β (U W')).hom ≫ U W' ◁ i.hom := by
    rw [← cancel_epi (U V ◁ k.hom), whisker_exchange_assoc, V'.2.naturality k.hom,
      reassoc_of% e₁, whisker_exchange, V.2.naturality_assoc k.hom]
  refine (Center.forget _).map_injective ?_
  change (V'.2.β (U W')).hom ≫ (W'.2.β (U V')).hom = 𝟙 _
  rw [← cancel_epi (i.hom ▷ U W'), reassoc_of% e₂, W'.2.naturality i.hom,
    reassoc_of% halfBraiding_comp_halfBraiding h₁, Category.comp_id]

end CatLib.TensorCategory.Center
