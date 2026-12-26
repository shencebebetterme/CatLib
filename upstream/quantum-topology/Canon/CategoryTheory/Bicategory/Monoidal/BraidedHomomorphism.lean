/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Braided and sylleptic monoidal homomorphisms.
-/
public import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

@[expose] public section
/-! # Braided and sylleptic monoidal homomorphisms -/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

/-- The mate of an associativity cell under the adjoint equivalences `a′ ⊣ a′•` and
`F a ⊣ F a•`: an invertible 2-cell from `1 ⊗ χ, χ, F a•` to `a′•, χ ⊗ 1, χ`. -/
def ωStar (ω : ∀ A B C, AssocCell χ A B C) (A B C : M) :
    S'.tensorHom (𝟙 (F.obj A)) (χ.app (B, C)) ≫ χ.app (A, S.tensorObj B C) ≫
        F.map (S.assocInvApp A B C) ≅
      S'.assocInvApp (F.obj A) (F.obj B) (F.obj C) ≫
        S'.tensorHom (χ.app (A, B)) (𝟙 (F.obj C)) ≫ χ.app (S.tensorObj A B, C) :=
  (λ_ _).symm ≪≫ whiskerRightIso (S'.assocCounitIso (F.obj A) (F.obj B) (F.obj C)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso ((ω A B C).symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso
      (S.assocUnitIso A B C).symm ≪≫ F.mapId _))) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))

variable {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S} {U' : TensorUnit S'}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'}

/-- A braiding cell at two objects: an invertible 2-cell from `b′, χ` to `χ, F b`. -/
abbrev BraidingCell (Br : BraidedMonoidalBicategory S π hπ U ν)
    (Br' : BraidedMonoidalBicategory S' π' hπ' U' ν') (A B : M) :=
  Br'.braiding.bApp (F.obj A) (F.obj B) ≫ χ.app (B, A) ≅
    χ.app (A, B) ≫ F.map (Br.braiding.bApp A B)

variable {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}

/-- A family of braiding cells is a modification if it is natural in the two objects. -/
abbrev BraidingCellNatural (u : ∀ A B, BraidingCell χ Br Br' A B) : Prop :=
  ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S'.tensorHom (F.map f) (F.map g) ◁ (u A' B').hom ≫ (pasteNat (tensorComparisonNat χ f g)
        (F.mapSquare (Br.braiding.bNat f g))).hom =
      (pasteNat (Br'.braiding.bNat (F.map f) (F.map g)) (tensorComparisonNat χ g f)).hom ≫
        (u A B).hom ▷ F.map (S.tensorHom g f)

/-- The axiom (SHA1), with the full twists `b, b ≅ 1` of the two syllepses: the pasting of
`u_{B,A}`, `u_{A,B}` and `F` of the full twist of the source is the full twist of the target,
whiskered by `χ`. -/
abbrev SyllepsisCompatible {Sy : SyllepticMonoidalBicategory S π hπ U ν}
    {Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν'}
    (u : ∀ A B, BraidingCell χ Sy.toBraidedMonoidalBicategory Sy'.toBraidedMonoidalBicategory A B) :
    Prop :=
  ∀ A B : M, (Sy'.syllepsis.fullTwistIso (F.obj A) (F.obj B)).hom ▷ χ.app (A, B) ≫
      (λ_ _).hom = (α_ _ _ _).hom ≫ _ ◁ (u B A).hom ≫ (α_ _ _ _).inv ≫
      (u A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫ χ.app (A, B) ◁ ((F.mapComp _ _).inv ≫
        F.map₂ (Sy.syllepsis.fullTwistIso A B).hom ≫ (F.mapId _).hom) ≫ (ρ_ _).hom

end CategoryTheory.Bicategory.TensorComparison
