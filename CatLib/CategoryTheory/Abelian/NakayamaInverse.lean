/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:35:20 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.NakayamaCoend
public import CatLib.CategoryTheory.Abelian.FiniteOpposite

/-! # A preimage under the Nakayama functor of a finite Frobenius category -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveNakayama
open CategoryTheory Category Limits Preadditive
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C]

open Opposite

def reverse (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    (P Q : C) : (P ⟶ Q) ≃ₗ[k] (op Q ⟶ op P) where
  toFun := Quiver.Hom.op
  invFun := Quiver.Hom.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V : C} {W : Cᵒᵖ} (d : Pair k (op V) W)
    (h : ∀ P : C, Projective P → Injective P)

def reverseForm (P : C) [p : Projective P] :
    (W.unop ⟶ P) ≃ₗ[k] Module.Dual k (P ⟶ V) :=
  let := Injective.injective_iff_projective_op.mp (h P p)
  reverse k W.unop P ≪≫ₗ d.form (op P) ≪≫ₗ (reverse k P V).dualMap

omit [FiniteAbelianCategory k C] in
theorem reverseForm_app (P : C) [p : Projective P] (x : W.unop ⟶ P) (y : P ⟶ V) :
    reverseForm d h P x y =
      letI := Injective.injective_iff_projective_op.mp (h P p)
      d.form (op P) x.op y.op := by rfl

def inverseForm (P : C) [Projective P] :
    (P ⟶ V) ≃ₗ[k] Module.Dual k (W.unop ⟶ P) :=
  Module.evalEquiv k (P ⟶ V) ≪≫ₗ (reverseForm d h P).dualMap

def inverse : Pair k W.unop V where
  form := inverseForm d h
  natural {P Q} hp hq f g x := by
    let := Injective.injective_iff_projective_op.mp (h P hp)
    let := Injective.injective_iff_projective_op.mp (h Q hq)
    exact (d.natural f.op x.op g.op).symm

theorem exists_preimage (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] (h : ∀ P : C, Projective P → Injective P) (V : C) :
    ∃ X, Nonempty (Pair k X V) := by
  let := FiniteAbelianCategory.op k (C := C)
  obtain ⟨W,⟨d⟩⟩ := exists_pair k (op V)
  exact ⟨W.unop,⟨inverse d h⟩⟩

end CatLib.ProjectiveNakayama
