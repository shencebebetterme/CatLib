/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Monoidal homomorphisms between monoidal bicategories.
-/
public import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Bicategory.EqToHom

@[expose] public section
/-! # Monoidal homomorphisms -/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'}

/-- `F` applied to a square `p ≫ x' ≅ x ≫ q`, conjugated by the comparisons `F.mapComp`. -/
def _root_.CategoryTheory.Pseudofunctor.mapSquare (F : M ⥤ᵖ M') {a b c d : M} {p : a ⟶ b}
    {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    F.map p ≫ F.map x' ≅ F.map x ≫ F.map q :=
  (F.mapComp p x').symm ≪≫ F.map₂Iso n ≪≫ F.mapComp x q

/-- The comparison `F(p ≫ q ≫ r) ≅ F(p) ≫ F(q) ≫ F(r)`. -/
def _root_.CategoryTheory.Pseudofunctor.mapComp₃ (F : M ⥤ᵖ M') {a b c d : M} (p : a ⟶ b)
    (q : b ⟶ c) (r : c ⟶ d) : F.map (p ≫ q ≫ r) ≅ F.map p ≫ F.map q ≫ F.map r :=
  F.mapComp p (q ≫ r) ≪≫ whiskerLeftIso (F.map p) (F.mapComp q r)

/-- The pseudonaturality 2-cell of a transformation `χ : F(-) ⊗ F(-) ⟶ F(- ⊗ -)` at a pair
of 1-cells. -/
def tensorComparisonNat {F : M ⥤ᵖ M'} (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)
    {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (F.map f) (F.map g) ≫ χ.app (A', B') ≅
      χ.app (A, B) ≫ F.map (S.tensorHom f g) :=
  χ.naturality (f ×ₘ g)

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

/-- An associativity cell of `χ` at three objects: an invertible 2-cell from
`χ ⊗ 1, χ, F a` to `a′, 1 ⊗ χ, χ`. -/
abbrev AssocCell (A B C : M) :=
  S'.tensorHom (χ.app (A, B)) (𝟙 (F.obj C)) ≫ χ.app (S.tensorObj A B, C) ≫
      F.map (S.assocApp A B C) ≅
    S'.assocApp (F.obj A) (F.obj B) (F.obj C) ≫ S'.tensorHom (𝟙 (F.obj A)) (χ.app (B, C)) ≫
      χ.app (A, S.tensorObj B C)

/-- A family of associativity cells is a modification if it is natural in the three objects. -/
abbrev AssocCellNatural (ω : ∀ A B C, AssocCell χ A B C) : Prop :=
  ∀ {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    S'.tensorHom (S'.tensorHom (F.map f) (F.map g)) (F.map h) ◁ (ω A' B' C').hom ≫
        (pasteNat (S'.assocNat (F.map f) (F.map g) (F.map h))
          (pasteNat (S'.tensorNat (idNat (F.map f)) (tensorComparisonNat χ g h))
            (tensorComparisonNat χ f (S.tensorHom g h)))).hom =
      (pasteNat (S'.tensorNat (tensorComparisonNat χ f g) (idNat (F.map h)))
          (pasteNat (tensorComparisonNat χ (S.tensorHom f g) h)
            (F.mapSquare (S.assocNat f g h)))).hom ≫
        (ω A B C).hom ▷ F.map (S.tensorHom f (S.tensorHom g h))

variable {U : TensorUnit S} {U' : TensorUnit S'} (ι : U'.unit ⟶ F.obj U.unit)

/-- A left unit cell at `A`: an invertible 2-cell from `l′` to `ι ⊗ 1, χ, F l`. -/
abbrev LeftUnitCell (A : M) :=
  U'.lApp (F.obj A) ≅ S'.tensorHom ι (𝟙 (F.obj A)) ≫ χ.app (U.unit, A) ≫ F.map (U.lApp A)

/-- A family of left unit cells is a modification if it is natural in the object. -/
abbrev LeftUnitCellNatural (γ : ∀ A, LeftUnitCell χ ι A) : Prop :=
  ∀ {A A' : M} (f : A ⟶ A'),
    S'.tensorHom (𝟙 U'.unit) (F.map f) ◁ (γ A').hom ≫
        (pasteNat (S'.tensorNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
            whiskerLeftIso ι (F.mapId U.unit).symm) (idNat (F.map f)))
          (pasteNat (tensorComparisonNat χ (𝟙 U.unit) f)
            (F.mapSquare (U.lNat f)))).hom =
      (U'.lNat (F.map f)).hom ≫ (γ A).hom ▷ F.map f

/-- A right unit cell at `A`: an invertible 2-cell from `1 ⊗ ι, χ, F r` to `r′`, for the
unitors `r : A ⊗ 1 ⟶ A`. -/
abbrev RightUnitCell (A : M) :=
  S'.tensorHom (𝟙 (F.obj A)) ι ≫ χ.app (A, U.unit) ≫ F.map (U.rApp A) ≅ U'.rApp (F.obj A)

/-- A family of right unit cells is a modification if it is natural in the object. -/
abbrev RightUnitCellNatural (δ : ∀ A, RightUnitCell χ ι A) : Prop :=
  ∀ {A A' : M} (f : A ⟶ A'),
    S'.tensorHom (F.map f) (𝟙 U'.unit) ◁ (δ A').hom ≫ (U'.rNat (F.map f)).hom =
      (pasteNat (S'.tensorNat (idNat (F.map f)) (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
            whiskerLeftIso ι (F.mapId U.unit).symm))
          (pasteNat (tensorComparisonNat χ f (𝟙 U.unit))
            (F.mapSquare (U.rNat f)))).hom ≫ (δ A).hom ▷ F.map f

end CategoryTheory.Bicategory.TensorComparison
