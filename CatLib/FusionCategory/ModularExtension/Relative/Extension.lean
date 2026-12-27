/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ExtensionIso
public import CatLib.FusionCategory.ModularExtension.Relative.MonoidalIso

@[expose] public section
/-!
# Braided functors out of a Deligne product

Let `P` be a Deligne product of the braided categories `C` and `D` by a functor `T` that is braided
for the product braiding. Braided functors `K : C ⥤ Z` and `L : D ⥤ Z` whose values centralize each
other extend to a braided functor `Φ : P ⥤ Z`, and `Φ (T (X, Y))` is `K X ⊗ L Y` as a monoidal
functor of the pair: `CatLib.TensorCategory.IsDeligneProduct.exists_extension_monoidallyIso`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct
open CategoryTheory.Functor (MonoidallyIso)

universe w v u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
  {Z : Type u₄} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z] [MonoidalPreadditive Z] [MonoidalLinear k Z] [HasFiniteBiproducts Z]

/-- **Extension to the Deligne product.** Braided functors `K` and `L` on the factors whose values
centralize each other extend to a braided functor on the product. -/
theorem IsDeligneProduct.exists_extension_monoidallyIso {T : C × D ⥤ P} [T.Monoidal]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (K : C ⥤ Z) [K.Braided] [K.Additive]
    [K.Linear k] (L : D ⥤ Z) [L.Braided] [L.Additive] [L.Linear k]
    (h : ∀ X Y, Centralizes (K.obj X) (L.obj Y)) :
    ∃ (Φ : P ⥤ Z) (_ : Φ.Braided), Φ.Additive ∧ Φ.Linear k ∧
      MonoidallyIso (T ⋙ Φ) (K.prod L ⋙ tensor Z) := by
  obtain ⟨Φ, hΦ, hadd, hlin, e, he⟩ := hT.exists_braided_extension_iso hb K L h
  exact ⟨Φ, hΦ, hadd, hlin, e, he⟩

end CatLib.TensorCategory
