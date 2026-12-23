/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:31:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Specialization.Morphism

/-! # Specialization respects tensor products and equations -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory LinearTensorProduct Filter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K L C : Type*} [Field K] [Field L] [Algebra K L]
  [Category* C] [Preadditive C] [Linear K C] {X Y Z U : C}
local notation "J" => of K L C

namespace Specializes
variable {A : Subalgebra K L} {φ : A →ₐ[K] K}
  {f g : (of K L C).obj X ⟶ (of K L C).obj Y} {u v : X ⟶ Y}

theorem eq (h : Specializes φ f u) (t : Specializes φ g v) (e : f = g) : u = v := by
  subst g
  exact h.unique t

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

theorem tensor {g : (J).obj Z ⟶ (J).obj U} {w : Z ⟶ U}
    (h : Specializes φ f u) (t : Specializes φ g w) :
    Specializes (X:=X ⊗ Z) (Y:=Y ⊗ U) φ (f ⊗ₘ g) (u ⊗ₘ w) := by
  induction h with
  | add _ _ a b =>
    simpa only [tensorHom_def,MonoidalPreadditive.add_whiskerRight,Preadditive.add_comp]
      using a.add b
  | term a p =>
    induction t with
    | add _ _ c d =>
      simpa only [tensorHom_def,MonoidalPreadditive.whiskerLeft_add,Preadditive.comp_add]
        using c.add d
    | term b q =>
      have e : (φ a • p) ⊗ₘ (φ b • q) = φ (a*b) • (p ⊗ₘ q) := by
        simp only [tensorHom_def,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
          Linear.smul_comp,Linear.comp_smul,smul_smul,map_mul,mul_comm (φ b)]
      rw [e]
      exact Specializes.term (φ:=φ) (a*b) (p ⊗ₘ q)

theorem left (h : Specializes φ f u) (Z : C) :
    Specializes (X:=Z ⊗ X) (Y:=Z ⊗ Y) φ ((J).obj Z ◁ f) (Z ◁ u) := by
  have e := (constant φ (𝟙 Z)).tensor h
  rw [(J).map_id,id_tensorHom,id_tensorHom] at e
  exact e

theorem right (h : Specializes φ f u) (Z : C) :
    Specializes (X:=X ⊗ Z) (Y:=Y ⊗ Z) φ (f ▷ (J).obj Z) (u ▷ Z) := by
  have e := h.tensor (constant φ (𝟙 Z))
  rw [(J).map_id,tensorHom_id,tensorHom_id] at e
  exact e

end Specializes
end CatLib.ScalarExtension
