/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:02:41 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.DimensionSum

/-! # The hyperbolic plane and its signed variant

For a form B of sign s, the form on two copies given by
B(x₀,y₁) - B(x₁,y₀) has sign -s. This constructs both the
ordinary symplectic plane and its odd orthogonal analogue.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer.SignedForm
open CategoryTheory MonoidalCategory Limits BraidedCategory Preadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type*} [CommRing k] {C : Type*} [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
    [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- The block matrix with off-diagonal entries 1 and -1. -/
def quarterTurn (X : C) : (⨁ fun _ : Bool => X) ≅ (⨁ fun _ : Bool => X) where
  hom := biproduct.lift fun j => if j then biproduct.π _ false else -biproduct.π _ true
  inv := biproduct.lift fun j => if j then -biproduct.π _ false else biproduct.π _ true
  hom_inv_id := by
    apply biproduct.hom_ext
    intro j
    cases j <;> simp
  inv_hom_id := by
    apply biproduct.hom_ext
    intro j
    cases j <;> simp

omit [SymmetricCategory C] [HasFiniteBiproducts C] in
private theorem neg_tensor {X Y Z T : C} (f : X ⟶ Y) (g : Z ⟶ T) :
    (-f) ⊗ₘ g = -(f ⊗ₘ g) := by
  have h : (-f) ▷ Z = -(f ▷ Z) := (tensorRight Z).map_neg
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, h, neg_comp]

variable [Linear k C] {t s : k} (P : SignedForm t s C)

theorem twist_symmetry :
    let X := fun _ : Bool => P.X
    let Y := fun _ : Bool => P.Y
    let e := quarterTurn P.X ≪≫ biproduct.mapIso (f := X) (g := Y) fun _ => P.self
    let b := (e.hom ⊗ₘ 𝟙 (⨁ X)) ≫ sumEvaluation X Y
    (β_ _ _).hom ≫ b = (-s) • b := by
  intro X Y e b
  let a := biproduct.π X false
  let c := biproduct.π X true
  have eq : b = (a ⊗ₘ c) ≫ P.bilinear - (c ⊗ₘ a) ≫ P.bilinear := by
    simp only [e, b, sumEvaluation, Fintype.sum_bool, Iso.trans_hom, biproduct.mapIso_hom,
      comp_add, tensorHom_comp_tensorHom_assoc, Category.assoc, biproduct.map_π,
      Category.id_comp, X, Y, quarterTurn, biproduct.lift_π_assoc,
      Bool.false_eq_true, ↓reduceIte, neg_comp, neg_tensor, sub_eq_add_neg,
      a, c, bilinear, Category.comp_id]
  have symm : (β_ P.X P.X).hom ≫ P.bilinear = s • P.bilinear := P.symmetry
  rw [eq, comp_sub, ← braiding_naturality_assoc, ← braiding_naturality_assoc,
    symm, Linear.comp_smul, Linear.comp_smul, neg_smul, smul_sub, neg_sub]

/-- Twist the exchange of two summands by a minus sign. -/
def double : SignedForm (t+t) (-s) C where
  X := ⨁ fun _ : Bool => P.X
  Y := ⨁ fun _ : Bool => P.Y
  pair := exactPairingBiproduct _ _
  self := quarterTurn P.X ≪≫ biproduct.mapIso fun _ => P.self
  dimension := by
    rw [crossingClosure_biproduct, Fintype.sum_bool, P.dimension, add_smul]
  symmetry := P.twist_symmetry

end CatLib.OrientedBrauer.SignedForm
