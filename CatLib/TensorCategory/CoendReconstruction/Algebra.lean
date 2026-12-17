/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:42:10 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.Multiplication

/-! # The algebra of matrix coefficients (EGNO §5.4)

Associativity is the coend relation for the associator, and the unit laws
are the relations for the unitors. The coherence of the functor transports
these three relations to the corresponding maps of vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) [F.Monoidal]

theorem tensorVector_assoc (X Y Z : C) (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    (F.map (α_ X Y Z).hom).hom
        ((μ F (X ⊗ Y) Z).hom ((μ F X Y).hom (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (μ F X (Y ⊗ Z)).hom (x ⊗ₜ[k] (μ F Y Z).hom (y ⊗ₜ[k] z)) :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[k] y ⊗ₜ[k] z)) (associativity F X Y Z)

theorem tensorForm_assoc (X Y Z : C)
    (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y)) (χ : Dual k (F.obj Z)) :
    (F.map (α_ X Y Z).hom).hom.dualMap (tensorForm F X (Y ⊗ Z) φ (tensorForm F Y Z ψ χ)) =
      tensorForm F (X ⊗ Y) Z (tensorForm F X Y φ ψ) χ := by
  apply tensorVector_ext F (X ⊗ Y) Z
  intro t z
  obtain ⟨u, rfl⟩ := (Functor.Monoidal.μIso F X Y).toLinearEquiv.surjective t
  induction u using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul x y =>
    change tensorForm F X (Y ⊗ Z) φ (tensorForm F Y Z ψ χ)
      ((F.map (α_ X Y Z).hom).hom ((μ F (X ⊗ Y) Z).hom
        ((μ F X Y).hom (x ⊗ₜ[k] y) ⊗ₜ[k] z))) =
      tensorForm F (X ⊗ Y) Z (tensorForm F X Y φ ψ) χ
        ((μ F (X ⊗ Y) Z).hom ((μ F X Y).hom (x ⊗ₜ[k] y) ⊗ₜ[k] z))
    rw [tensorVector_assoc, tensorForm_apply, tensorForm_apply, tensorForm_apply,
      tensorForm_apply, mul_assoc]

theorem tensorVector_leftUnitor (X : C) (r : k) (x : F.obj X) :
    (F.map (λ_ X).hom).hom ((μ F (𝟙_ C) X).hom ((ε F).hom r ⊗ₜ[k] x)) = r • x :=
  congrArg (fun g => ModuleCat.Hom.hom g (r ⊗ₜ[k] x)) (Functor.LaxMonoidal.left_unitality F X).symm

theorem tensorVector_rightUnitor (X : C) (x : F.obj X) (r : k) :
    (F.map (ρ_ X).hom).hom ((μ F X (𝟙_ C)).hom (x ⊗ₜ[k] (ε F).hom r)) = r • x :=
  congrArg (fun g => ModuleCat.Hom.hom g (x ⊗ₜ[k] r)) (Functor.LaxMonoidal.right_unitality F X).symm

theorem tensorForm_leftUnitor (X : C) (φ : Dual k (F.obj X)) :
    (F.map (λ_ X).hom).hom.dualMap φ = tensorForm F (𝟙_ C) X (η F).hom φ := by
  apply tensorVector_ext F (𝟙_ C) X
  intro t x
  obtain ⟨r, rfl⟩ := (Functor.Monoidal.εIso F).toLinearEquiv.surjective t
  change φ ((F.map (λ_ X).hom).hom ((μ F (𝟙_ C) X).hom ((ε F).hom r ⊗ₜ[k] x))) =
    tensorForm F (𝟙_ C) X (η F).hom φ ((μ F (𝟙_ C) X).hom ((ε F).hom r ⊗ₜ[k] x))
  rw [tensorVector_leftUnitor, tensorForm_apply, map_smul]
  exact congrArg (· * φ x) ((Functor.Monoidal.εIso F).toLinearEquiv.symm_apply_apply r).symm

theorem tensorForm_rightUnitor (X : C) (φ : Dual k (F.obj X)) :
    (F.map (ρ_ X).hom).hom.dualMap φ = tensorForm F X (𝟙_ C) φ (η F).hom := by
  apply tensorVector_ext F X (𝟙_ C)
  intro x t
  obtain ⟨r, rfl⟩ := (Functor.Monoidal.εIso F).toLinearEquiv.surjective t
  change φ ((F.map (ρ_ X).hom).hom ((μ F X (𝟙_ C)).hom (x ⊗ₜ[k] (ε F).hom r))) =
    tensorForm F X (𝟙_ C) φ (η F).hom ((μ F X (𝟙_ C)).hom (x ⊗ₜ[k] (ε F).hom r))
  rw [tensorVector_rightUnitor, tensorForm_apply, map_smul, mul_comm]
  exact congrArg (· * φ x) ((Functor.Monoidal.εIso F).toLinearEquiv.symm_apply_apply r).symm

variable [HasCoend (bifunctor F)]
local notation "Q" => Coend F

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing Q where
  left_distrib a b c := map_add (multiplication F a) b c
  right_distrib a b c := map_add ((multiplication F).flip c) a b
  mul_zero a := map_zero (multiplication F a)
  zero_mul a := map_zero ((multiplication F).flip a)

theorem coeff_mul_assoc (X Y Z : C)
    (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y)) (χ : Dual k (F.obj Z))
    (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    coeff F X φ x * coeff F Y ψ y * coeff F Z χ z =
      coeff F X φ x * (coeff F Y ψ y * coeff F Z χ z) := by
  rw [coeff_mul_coeff, coeff_mul_coeff, coeff_mul_coeff, coeff_mul_coeff,
    ← tensorForm_assoc, relation, tensorVector_assoc]

/-- Multiplication of coefficients gives a unital, associative ring. -/
instance ring : Ring Q where
  mul_assoc a b c := by
    induction a using coeff_induction F with
    | zero => simp
    | add _ _ ha hb => rw [add_mul, add_mul, ha, hb, add_mul]
    | pure X φ x =>
      induction b using coeff_induction F with
      | zero => simp
      | add _ _ ha hb => rw [mul_add, add_mul, ha, hb, add_mul, mul_add]
      | pure Y ψ y =>
        induction c using coeff_induction F with
        | zero => simp
        | add _ _ ha hb => rw [mul_add, ha, hb, mul_add, mul_add]
        | pure Z χ z => exact coeff_mul_assoc F X Y Z φ ψ χ x y z
  one_mul a := by
    induction a using coeff_induction F with
    | zero => exact mul_zero _
    | add _ _ ha hb => rw [mul_add, ha, hb]
    | pure X φ x =>
      rw [one_eq_coeff, coeff_mul_coeff, ← tensorForm_leftUnitor, relation,
        tensorVector_leftUnitor, one_smul]
  mul_one a := by
    induction a using coeff_induction F with
    | zero => exact zero_mul _
    | add _ _ ha hb => rw [add_mul, ha, hb]
    | pure X φ x =>
      rw [one_eq_coeff, coeff_mul_coeff, ← tensorForm_rightUnitor, relation,
        tensorVector_rightUnitor, one_smul]

/-- The algebra structure uses the existing vector space on the coend. -/
instance algebra : Algebra k Q :=
  Algebra.ofModule (fun r x y => map_smul ((multiplication F).flip y) r x)
    (fun r x y => map_smul (multiplication F x) r y)

end CatLib.MatrixCoefficient
