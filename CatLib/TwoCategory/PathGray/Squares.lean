/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.TensorSquares
public import CatLib.TwoCategory.Classification.Centre.Cells

@[expose] public section
/-! # Squares of linear Gray categories without their sides -/

universe w u

open CategoryTheory Bicategory CatLib.TwoCategory LinearTwoCat

namespace CatLib.TwoCategory.PathGray

open CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k]

section Functor

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)

/-- The image of a left whiskering, without its ends. -/
theorem cell_map_whiskerLeft {a b c : B} (p : a ⟶ b) {q q' : b ⟶ c} (θ : q ⟶ q') :
    cell ((F.map a c).map (p ◁ θ)) = cell ((F.map a b).obj p ◁ (F.map b c).map θ) := by
  rw [F.map_whiskerLeft, cell_eqToHom_comp, cell_comp_eqToHom]

/-- The image of a right whiskering, without its ends. -/
theorem cell_map_whiskerRight {a b c : B} {p p' : a ⟶ b} (η : p ⟶ p') (q : b ⟶ c) :
    cell ((F.map a c).map (η ▷ q)) = cell ((F.map a b).map η ▷ (F.map b c).obj q) := by
  rw [F.map_whiskerRight, cell_eqToHom_comp, cell_comp_eqToHom]

end Functor

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

end CatLib.TwoCategory.PathGray
