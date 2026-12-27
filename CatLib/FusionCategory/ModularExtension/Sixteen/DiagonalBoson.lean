/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Sixteen.Structure
public import CatLib.TensorCategory.CyclicAlgebraComm
public import CatLib.TensorCategory.CyclicAlgebraSeparable
public import CatLib.TensorCategory.DeligneProductPremodular
public import CatLib.TensorCategory.Module.AlgebraTensor

@[expose] public section
/-! # The diagonal boson of a Deligne product and its algebra -/

universe v v₄ u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

section ProdBraided

variable {M : Type u₁} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]
  {K : Type u₂} [Category.{v} K] [MonoidalCategory K] [BraidedCategory K]
  {P : Type u₃} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {T : M × K ⥤ P} [T.Monoidal]

/-- For a monoidal functor `T : M × K ⥤ P` that is braided for the product braiding, the
objects `T (x, y)` and `T (x', y')` centralize each other when `x` and `x'` do in `M` and `y`
and `y'` do in `K`. -/
theorem IsProdBraided.centralize_obj_obj (hT : IsProdBraided T) {x x' : M} {y y' : K}
    (hx : Centralizes x x') (hy : Centralizes y y') :
    Centralizes (T.obj (x, y)) (T.obj (x', y')) := by
  have h1 := hT x x' y y'
  have h2 := hT x' x y' y
  have h3 : Prod.mkHom (β_ x x').hom (β_ y y').hom ≫ Prod.mkHom (β_ x' x).hom (β_ y' y).hom =
      𝟙 ((x, y) ⊗ (x', y') : M × K) := Prod.ext hx hy
  simp only [Centralizes, doubleBraiding, Iso.trans_hom]
  rw [← cancel_mono (μ T (x, y) (x', y')), Category.assoc, ← h2, ← reassoc_of% h1, ← T.map_comp,
    h3, T.map_id, Category.comp_id, Category.id_comp]

end ProdBraided

end CatLib.TensorCategory
