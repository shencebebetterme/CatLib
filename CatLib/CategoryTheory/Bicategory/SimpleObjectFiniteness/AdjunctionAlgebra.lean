/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Condensation.Separable
/-
The algebra of endomorphisms of an adjunction.
-/
public import CatLib.CategoryTheory.Bicategory.HomModule.EssSurj

@[expose] public section
/-!
# The algebra of an adjunction

An adjunction `l ⊣ r` makes `l ≫ r` an algebra of `EndCat a`; it is separable when the counit has
a section, and the adjunction then splits every algebra isomorphic to it.

* `CategoryTheory.Bicategory.adjunctionAlgebra`: the algebra.
* `CategoryTheory.Bicategory.isSeparableAlgebra_adjunctionAlgebra`: separability.
* `CategoryTheory.Bicategory.exists_monadSplitting_of_iso`: the splitting of an isomorphic algebra.
-/

noncomputable section

universe w w' v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w', v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}
  (adj : Bicategory.Adjunction l r)

/-- The algebra of an adjunction in the category of 1-endomorphisms. -/
def adjunctionAlgebra : Mon (EndCat a) where
  X := EndCat.of (l ≫ r)
  mon :=
    { one := adj.unit
      mul := adj.monadMulHom
      one_mul := adj.whiskerLeft_unit_monadMulHom
      mul_one := adj.unit_whiskerRight_monadMulHom
      mul_assoc := (Iso.inv_comp_eq (α_ (l ≫ r) (l ≫ r) (l ≫ r))).2 (adj.monadMulHom_assoc)
        |>.symm }

/-- A section of the counit makes the algebra of the adjunction separable. -/
theorem isSeparableAlgebra_adjunctionAlgebra {sec : 𝟙 b ⟶ r ≫ l}
    (hsec : sec ≫ adj.counit = 𝟙 (𝟙 b)) :
    CatLib.IsSeparableAlgebraObject (adjunctionAlgebra adj).X := by
  obtain ⟨s, ⟨hl, hr⟩, hs⟩ := adj.isSeparable_of_counit_section hsec
  exact ⟨s, ⟨hr, hl⟩, hs⟩

/-- An adjunction splits every algebra isomorphic to its own. -/
theorem exists_monadSplitting_of_iso {R : Mon (EndCat a)} (φ : adjunctionAlgebra adj ≅ R) :
    letI := monadOfAlgebra R
    ∃ S : MonadSplitting R.X.hom l r, S.adj = adj := by
  let _ := monadOfAlgebra R
  let e : EndCat.of (l ≫ r) ≅ R.X := (Mon.forget (EndCat a)).mapIso φ
  let ψ : l ≫ r ≅ R.X.hom :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  refine ⟨{ adj := adj, ψ := ψ, mul := ?_ }, rfl⟩
  have h : adj.monadMulHom ≫ ψ.hom =
      ((l ≫ r) ◁ ψ.hom ≫ ψ.hom ▷ R.X.hom) ≫ monadMul R.X.hom := φ.hom.isMonHom_hom.mul_hom
  rw [h, Category.assoc, whisker_exchange_assoc]

end CategoryTheory.Bicategory
