/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.Center.InductionCoend.
-/
module
/-
The induced object `⨁ᵢ X'ᵢ ⊗ V ⊗ Xᵢ` is a conjugation coend.
-/
public import Canon.Lemmas.Center.ConjCoend.Additional
public import Canon.Lemmas.Center.Induction.Additional
public import Canon.Lemmas.Center.InductionCoend

@[expose] public section
/-! # The induced object is a conjugation coend -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable (V : C) {A W : C}

/-- Two half-braidings with the same components are equal. -/
theorem halfBraiding_ext {T : C} {b b' : HalfBraiding T}
    (hβ : ∀ U, (b.β U).hom = (b'.β U).hom) : b = b' := by
  cases b
  cases b'
  congr
  funext U
  exact Iso.ext (hβ U)

end Bend

section Coend

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

/-- The morphisms `conjIota` turn the half-braiding `sigma` into `conjIota` of a tensor
product. -/
theorem conjIota_sigma (Z Z' U U' : C) [ExactPairing Z Z'] [ExactPairing U U'] :
    conjIota X' V h Z Z' ▷ U ≫ (α_ Z (indObj X X' V) U).hom ≫ Z ◁ sigma X' V h U U' =
      (α_ V Z U).hom ≫ conjIota X' V h (Z ⊗ U) (U' ⊗ Z') ≫ (α_ Z U (indObj X X' V)).hom := by
  dsimp only [conjIota]
  calc
    _ = 𝟙 _ ⊗≫ η_ Z Z' ▷ ((V ⊗ Z) ⊗ U) ⊗≫
          Z ◁ (iota X' V h Z Z' ▷ U ≫ sigma X' V h U U') := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ Z Z' ▷ ((V ⊗ Z) ⊗ U) ⊗≫
          Z ◁ (pushR V U U' Z' Z U ≫ U ◁ iota X' V h (Z ⊗ U) (U' ⊗ Z')) := by
      rw [iota_whiskerRight_sigma, braidComp]
    _ = _ := by
      dsimp only [pushR]
      rw [ExactPairing.tensor_coevaluation]
      monoidal

omit [Fintype ι] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The unit of the induction is `conjIota` at the unit object. -/
theorem inductionUnit_eq :
    inductionUnit X' V h =
      (ρ_ V).inv ≫ conjIota X' V h (𝟙_ C) (𝟙_ C) ≫ (λ_ (indObj X X' V)).hom := by
  dsimp only [inductionUnit, conjIota]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The unit of the induction followed by the half-braiding is `conjIota`. -/
theorem inductionUnit_sigma (Z Z' : C) [ExactPairing Z Z'] :
    inductionUnit X' V h ▷ Z ≫ sigma X' V h Z Z' = conjIota X' V h Z Z' := by
  have key := conjIota_sigma X' V h (𝟙_ C) (𝟙_ C) Z Z'
  have nat := conjIota_natural X' V h (𝟙_ C ⊗ Z) (Z' ⊗ 𝟙_ C) Z Z' (λ_ Z).hom
  have e : conjIota X' V h (𝟙_ C ⊗ Z) (Z' ⊗ 𝟙_ C) =
      V ◁ (λ_ Z).hom ≫ conjIota X' V h Z Z' ≫ (λ_ Z).inv ▷ indObj X X' V := by
    rw [← Category.assoc, nat, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  rw [e] at key
  rw [inductionUnit_eq]
  calc
    _ = 𝟙 _ ⊗≫ (conjIota X' V h (𝟙_ C) (𝟙_ C) ▷ Z ≫ (α_ (𝟙_ C) (indObj X X' V) Z).hom ≫
          𝟙_ C ◁ sigma X' V h Z Z') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [key]; monoidal

end Coend

end CenterInduction
