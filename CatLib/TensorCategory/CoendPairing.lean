/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.DualCoend
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
/-! # The pairing of the coend `F = ∫ X ⊗ X∨` and the quotient Hopf algebra by its annihilator -/

universe v₁ v₂ u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits
open scoped MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` from `X ⊗ X∨ ⊗ Y ⊗ Y∨` to the
unit object: the braiding of `X∨` with `Y` followed by the braiding of `Y` with `X∨`, between
the identities of `X` and of `Y∨`, and then the two evaluations `ev_X : X ⊗ X∨ ⟶ 𝟙` and
`ev_Y : Y ⊗ Y∨ ⟶ 𝟙`. -/
def coendPairingTangle (X Y : C) : (X ⊗ (ᘁX : C)) ⊗ (Y ⊗ (ᘁY : C)) ⟶ 𝟙_ C :=
  (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
    X ◁ (((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C)) ≫
      X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫
        (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom

/-- The morphism `ω : F ⊗ F ⟶ 𝟙` is the pairing of the coend `F = ∫^{X ∈ C} X ⊗ X∨`: the
object `F` of `Ĉ` with the morphisms `i_X : X ⊗ X∨ ⟶ F` is the coend, and for all objects
`X`, `Y` of `C`
`ω ∘ (i_X ⊗ i_Y) = (ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)`
as morphisms from `X ⊗ X∨ ⊗ Y ⊗ Y∨` to the unit object, the right-hand side being a morphism
of `C` carried to `Ĉ` by the monoidal functor `ι`.  The pairing is unique when the morphisms
`i_X ⊗ i_Y` are jointly epimorphic. -/
def IsPairingOfCoend (ι : C ⥤ D) [ι.Monoidal] (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F)
    (ω : F ⊗ F ⟶ 𝟙_ D) : Prop :=
  IsDualCoend ι F i ∧
    ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω =
      Functor.LaxMonoidal.μ ι (X ⊗ (ᘁX : C)) (Y ⊗ (ᘁY : C)) ≫
        ι.map (coendPairingTangle X Y) ≫ Functor.OplaxMonoidal.η ι

end CatLib.TensorCategory
