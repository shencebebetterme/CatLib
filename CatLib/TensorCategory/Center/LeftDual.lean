/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Dual
public import Mathlib.CategoryTheory.Monoidal.Opposite

@[expose] public section
/-! # Left duals and half-braidings -/

open CategoryTheory MonoidalCategory ExactPairing MonoidalOpposite

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An exact pairing of `X` and `Y` is an exact pairing of `Y` and `X` in the monoidal opposite
category, with the same coevaluation and evaluation. -/
@[reducible]
def exactPairingMop (X Y : C) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) where
  coevaluation' := (η_ X Y).mop
  evaluation' := (ε_ X Y).mop
  coevaluation_evaluation' := Quiver.Hom.unmop_inj (evaluation_coevaluation X Y)
  evaluation_coevaluation' := Quiver.Hom.unmop_inj (coevaluation_evaluation X Y)

/-- A half-braiding on `X` gives a half-braiding on `X` in the monoidal opposite category: its
component at `U` is the inverse of the given one. -/
def HalfBraiding.toMop {X : C} (b : HalfBraiding X) : HalfBraiding (mop X) where
  β U := (b.β U.unmop).symm.mop
  monoidal U V := Quiver.Hom.unmop_inj (b.monoidal_inv V.unmop U.unmop)
  naturality {U V} f := Quiver.Hom.unmop_inj (by
    have n := b.naturality f.unmop
    change f.unmop ▷ X ≫ (b.β V.unmop).inv = (b.β U.unmop).inv ≫ X ◁ f.unmop
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, n])

/-- Bending along an exact pairing of `B` and `A`: a morphism `m : A ⊗ Z ⟶ Z ⊗ A` gives the
morphism `Z ⊗ B ⟶ B ⊗ Z` that creates `B ⊗ A` on the left by the coevaluation, applies `m`
in the middle and removes `A ⊗ B` on the right by the evaluation. -/
def ExactPairing.rotateLeft (A B : C) [ExactPairing B A] {Z : C} (m : A ⊗ Z ⟶ Z ⊗ A) :
    Z ⊗ B ⟶ B ⊗ Z :=
  (λ_ (Z ⊗ B)).inv ≫ η_ B A ▷ (Z ⊗ B) ≫ (α_ (B ⊗ A) Z B).inv ≫ (α_ B A Z).hom ▷ B ≫
    (B ◁ m) ▷ B ≫ (α_ B Z A).inv ▷ B ≫ (α_ (B ⊗ Z) A B).hom ≫ (B ⊗ Z) ◁ ε_ B A ≫
      (ρ_ (B ⊗ Z)).hom

/-- The morphism bent to the left, with the coherence isomorphisms left implicit. -/
theorem ExactPairing.rotateLeft_eq (A B : C) [ExactPairing B A] {Z : C} (m : A ⊗ Z ⟶ Z ⊗ A) :
    rotateLeft A B m =
      𝟙 _ ⊗≫ η_ B A ▷ (Z ⊗ B) ⊗≫ B ◁ m ▷ B ⊗≫ (B ⊗ Z) ◁ ε_ B A ⊗≫ 𝟙 _ := by
  dsimp only [rotateLeft]; monoidal

section OpLax

variable {Y : C} (δ : ∀ U : C, U ⊗ Y ⟶ Y ⊗ U)

/-- A family of morphisms `δ U : U ⊗ Y ⟶ Y ⊗ U` that is natural in `U`, multiplicative in `U`
and the canonical isomorphism at the unit has a right inverse at every object `U` with a right
dual `U'`: the morphism `δ U'` bent along the pairing. -/
theorem oplax_hom_inv_id
    (nat : ∀ {U V : C} (f : U ⟶ V), f ▷ Y ≫ δ V = δ U ≫ Y ◁ f)
    (mon : ∀ U V : C, δ (U ⊗ V) =
      (α_ U V Y).hom ≫ U ◁ δ V ≫ (α_ U Y V).inv ≫ δ U ▷ V ≫ (α_ Y U V).hom)
    (unit : δ (𝟙_ C) = (λ_ Y).hom ≫ (ρ_ Y).inv)
    (U U' : C) [ExactPairing U U'] :
    δ U ≫ rotateLeft U' U (δ U') = 𝟙 (U ⊗ Y) := by
  have h := congrArg Quiver.Hom.unmop (@lax_hom_inv_id Cᴹᵒᵖ _ _ (mop Y)
    (fun V => (δ V.unmop).mop) (fun f => Quiver.Hom.unmop_inj (nat f.unmop))
    (fun V W => Quiver.Hom.unmop_inj (mon W.unmop V.unmop)) (Quiver.Hom.unmop_inj unit)
    (mop U') (mop U) (exactPairingMop U U'))
  simp only [rotate_eq_comp] at h
  exact h

/-- A family of morphisms `δ U : U ⊗ Y ⟶ Y ⊗ U` that is natural in `U`, multiplicative in `U`
and the canonical isomorphism at the unit has a left inverse at every object `U` with a right
dual `U'`: the morphism `δ U'` bent along the pairing. -/
theorem oplax_inv_hom_id
    (nat : ∀ {U V : C} (f : U ⟶ V), f ▷ Y ≫ δ V = δ U ≫ Y ◁ f)
    (mon : ∀ U V : C, δ (U ⊗ V) =
      (α_ U V Y).hom ≫ U ◁ δ V ≫ (α_ U Y V).inv ≫ δ U ▷ V ≫ (α_ Y U V).hom)
    (unit : δ (𝟙_ C) = (λ_ Y).hom ≫ (ρ_ Y).inv)
    (U U' : C) [ExactPairing U U'] :
    rotateLeft U' U (δ U') ≫ δ U = 𝟙 (Y ⊗ U) := by
  have h := congrArg Quiver.Hom.unmop (@lax_inv_hom_id Cᴹᵒᵖ _ _ (mop Y)
    (fun V => (δ V.unmop).mop) (fun f => Quiver.Hom.unmop_inj (nat f.unmop))
    (fun V W => Quiver.Hom.unmop_inj (mon W.unmop V.unmop)) (Quiver.Hom.unmop_inj unit)
    (mop U') (mop U) (exactPairingMop U U'))
  simp only [rotate_eq_comp] at h
  exact h

end OpLax

section LeftDual

variable {X : C} (b : HalfBraiding X) (X' : C) [ExactPairing X' X]

/-- A half-braiding on `X`, bent along a pairing of `X'` with `X`, is natural in the second
object. -/
theorem HalfBraiding.rotateLeft_naturality {U V : C} (f : U ⟶ V) :
    f ▷ X' ≫ rotateLeft X X' (b.β V).hom = rotateLeft X X' (b.β U).hom ≫ X' ◁ f := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.rotate_inv_naturality Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop U) (mop V) f.mop)
  simp only [rotate_eq_comp] at h
  exact h

/-- A half-braiding on `X`, bent along a pairing of `X'` with `X`, is multiplicative: the value
at `U ⊗ V` is the composite of the values at `V` and at `U`. -/
theorem HalfBraiding.rotateLeft_monoidal (U V : C) :
    rotateLeft X X' (b.β (U ⊗ V)).hom =
      (α_ U V X').hom ≫ U ◁ rotateLeft X X' (b.β V).hom ≫ (α_ U X' V).inv ≫
        rotateLeft X X' (b.β U).hom ▷ V ≫ (α_ X' U V).hom := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.rotate_inv_monoidal Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop V) (mop U))
  simp only [rotate_eq_comp] at h
  exact h

/-- A half-braiding on `X` at the unit, bent along a pairing of `X'` with `X`, is the canonical
isomorphism `𝟙_ C ⊗ X' ≅ X' ⊗ 𝟙_ C`. -/
theorem HalfBraiding.rotateLeft_unit :
    rotateLeft X X' (b.β (𝟙_ C)).hom = (λ_ X').hom ≫ (ρ_ X').inv := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.rotate_inv_unit Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X))
  simp only [rotate_eq_comp] at h
  exact h

/-- The coevaluation of a pairing of `X'` with `X` commutes with the half-braidings, when `X'`
carries the isomorphisms whose inverses are the bent half-braiding of `X` and the unit the
canonical one. -/
theorem HalfBraiding.coevaluation_comm_left {U : C} (e : X' ⊗ U ≅ U ⊗ X')
    (he : e.inv = rotateLeft X X' (b.β U).hom) :
    η_ X' X ▷ U ≫ (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
        (α_ U X' X).hom =
      ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X' X := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.coevaluation_comm Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop U))
  simp only [rotate_eq_comp] at h
  have h' : U ◁ η_ X' X ≫ (α_ U X' X).inv ≫ rotateLeft X X' (b.β U).hom ▷ X ≫
      (α_ X' U X).hom ≫ X' ◁ (b.β U).inv ≫ (α_ X' X U).inv =
        ((ρ_ U).hom ≫ (λ_ U).inv) ≫ η_ X' X ▷ U := h
  rw [← he] at h'
  have key : (α_ U X' X).inv ≫ e.inv ▷ X ≫ (α_ X' U X).hom ≫ X' ◁ (b.β U).inv ≫
      (α_ X' X U).inv ≫ (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
        (α_ U X' X).hom = 𝟙 _ := by
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  calc η_ X' X ▷ U ≫ (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
        (α_ U X' X).hom
      = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (((ρ_ U).hom ≫ (λ_ U).inv) ≫ η_ X' X ▷ U) ≫
          (α_ X' X U).hom ≫ X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫
            (α_ U X' X).hom := by simp
    _ = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ X' X ≫ ((α_ U X' X).inv ≫ e.inv ▷ X ≫
          (α_ X' U X).hom ≫ X' ◁ (b.β U).inv ≫ (α_ X' X U).inv ≫ (α_ X' X U).hom ≫
            X' ◁ (b.β U).hom ≫ (α_ X' U X).inv ≫ e.hom ▷ X ≫ (α_ U X' X).hom) := by
        rw [← h']; simp only [Category.assoc]
    _ = _ := by rw [key, Category.comp_id]

/-- The evaluation of a pairing of `X'` with `X` commutes with the half-braidings, when `X'`
carries the isomorphisms whose inverses are the bent half-braiding of `X` and the unit the
canonical one. -/
theorem HalfBraiding.evaluation_comm_left {U : C} (e : X' ⊗ U ≅ U ⊗ X')
    (he : e.inv = rotateLeft X X' (b.β U).hom) :
    ε_ X' X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
        (α_ U X X').hom) ≫ U ◁ ε_ X' X := by
  have h := congrArg Quiver.Hom.unmop (@HalfBraiding.evaluation_comm Cᴹᵒᵖ _ _ (mop X)
    b.toMop (mop X') (exactPairingMop X' X) (mop U))
  simp only [rotate_eq_comp] at h
  have h' : U ◁ ε_ X' X ≫ (ρ_ U).hom ≫ (λ_ U).inv =
      ((α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
        X ◁ rotateLeft X X' (b.β U).hom ≫ (α_ X X' U).inv) ≫ ε_ X' X ▷ U := h
  rw [← he] at h'
  have key : ((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
      (α_ U X X').hom) ≫ (α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
        X ◁ e.inv ≫ (α_ X X' U).inv = 𝟙 _ := by
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  calc ε_ X' X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv
      = (((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
          (α_ U X X').hom) ≫ (α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
            X ◁ e.inv ≫ (α_ X X' U).inv) ≫ ε_ X' X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        rw [key, Category.id_comp]
    _ = ((α_ X X' U).hom ≫ X ◁ e.hom ≫ (α_ X U X').inv ≫ (b.β U).hom ▷ X' ≫
          (α_ U X X').hom) ≫ (((α_ U X X').inv ≫ (b.β U).inv ▷ X' ≫ (α_ X U X').hom ≫
            X ◁ e.inv ≫ (α_ X X' U).inv) ≫ ε_ X' X ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        simp only [Category.assoc]
    _ = _ := by rw [← h']; simp

end LeftDual

section Braided

variable [BraidedCategory C]

end Braided

end CategoryTheory
