/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:10:15 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurAlgebra

/-! # Rotating an endomorphism around a Frobenius cup

The algebra and coalgebra maps are transposes of one another. Two
nested cups reduce the reversal of convolution to the same sliding
identity on the individual factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C}

def nested (u : 𝟙_ C ⟶ A ⊗ A) : 𝟙_ C ⟶ (A ⊗ A) ⊗ (A ⊗ A) :=
  u ⊗≫ (A ◁ u) ▷ A ⊗≫ 𝟙 _

theorem nested_outer (u : 𝟙_ C ⟶ A ⊗ A) {x z : A ⟶ A}
    (h : u ≫ x ▷ A = u ≫ A ◁ z) :
    nested u ≫ (x ▷ A) ▷ (A ⊗ A) = nested u ≫ (A ⊗ A) ◁ (A ◁ z) := by
  unfold nested
  calc
    _ = u ⊗≫ (A ◁ u ≫ x ▷ (A ⊗ A)) ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = (u ≫ x ▷ A) ⊗≫ (A ◁ u) ▷ A ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = u ⊗≫ ((A ⊗ 𝟙_ C) ◁ z ≫ (A ◁ u) ▷ A) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem nested_inner (u : 𝟙_ C ⟶ A ⊗ A) {y w : A ⟶ A}
    (h : u ≫ y ▷ A = u ≫ A ◁ w) :
    nested u ≫ (A ◁ y) ▷ (A ⊗ A) = nested u ≫ (A ⊗ A) ◁ (w ▷ A) := by
  unfold nested
  calc
    _ = u ⊗≫ (A ◁ (u ≫ y ▷ A)) ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

theorem nested_tensor (u : 𝟙_ C ⟶ A ⊗ A) {x y z w : A ⟶ A}
    (hx : u ≫ x ▷ A = u ≫ A ◁ z) (hy : u ≫ y ▷ A = u ≫ A ◁ w) :
    nested u ≫ (x ⊗ₘ y) ▷ (A ⊗ A) = nested u ≫ (A ⊗ A) ◁ (w ⊗ₘ z) := by
  rw [MonoidalCategory.tensorHom_def,comp_whiskerRight,← assoc,nested_outer u hx,
    assoc,whisker_exchange,← assoc,nested_inner u hy,assoc,← whiskerLeft_comp,
    MonoidalCategory.tensorHom_def]

variable [MonObj A] [ComonObj A]
local notation "u" => η[A] ≫ ComonObj.comul (X := A)
local notation "d" => ComonObj.comul (X := A)
variable (frob : IsFrobeniusAlgebraObject A)
include frob

theorem split_left : d = (ρ_ A).inv ≫ A ◁ u ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  rw [whiskerLeft_comp,assoc,← frob.1,← assoc (A ◁ η[A]),
    MonObj.mul_one,Iso.inv_hom_id_assoc]

theorem split_right : d = (λ_ A).inv ≫ (u) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
  rw [comp_whiskerRight,assoc,← frob.2,← assoc (η[A] ▷ A),
    MonObj.one_mul,Iso.inv_hom_id_assoc]

theorem transpose_comul : u ≫ (d) ▷ A = nested u ≫ (A ⊗ A) ◁ μ[A] := by
  calc
    _ = u ≫ A ◁ d ≫ (α_ A A A).inv := by
      rw [assoc,assoc,← assoc (ComonObj.comul (X := A)) (A ◁ d),
        ComonObj.comul_assoc,assoc,assoc,Iso.hom_inv_id,comp_id]
    _ = _ := by
      conv_lhs => arg 2; arg 1; arg 2; rw [split_right frob]
      unfold nested
      monoidal

theorem transpose_mul : u ≫ A ◁ d = nested u ≫ μ[A] ▷ (A ⊗ A) := by
  calc
    _ = u ≫ (d) ▷ A ≫ (α_ A A A).hom := by rw [assoc,assoc,ComonObj.comul_assoc]
    _ = _ := by
      conv_lhs => arg 2; arg 1; arg 1; rw [split_left frob]
      unfold nested
      monoidal

theorem rotate_product {x y z w : A ⟶ A}
    (hx : u ≫ x ▷ A = u ≫ A ◁ z) (hy : u ≫ y ▷ A = u ≫ A ◁ w) :
    u ≫ (d ≫ (x ⊗ₘ y) ≫ μ[A]) ▷ A = u ≫ A ◁ (d ≫ (w ⊗ₘ z) ≫ μ[A]) := by
  rw [comp_whiskerRight,comp_whiskerRight,whiskerLeft_comp,whiskerLeft_comp,
    ← assoc,transpose_comul frob,← assoc u,transpose_mul frob]
  rw [assoc,whisker_exchange_assoc,← assoc,nested_tensor u hx hy,assoc,
    whisker_exchange,assoc,← whisker_exchange_assoc,← whisker_exchange]

end CatLib.QuantumSchur
