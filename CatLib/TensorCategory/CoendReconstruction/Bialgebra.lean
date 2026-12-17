/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:43:47 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.Algebra
public import CatLib.TensorCategory.Reconstruction.Counit
public import CatLib.HopfAlgebra.CoendCongr

/-! # Bialgebra structure on the coend (EGNO 5.4.1)

The coproduct may be computed in any basis by duality with composition of
natural endomorphisms. On a product fiber, use the tensor product basis.
This proves multiplicativity without taking a completed tensor product of
endomorphism algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)

section Coalgebra
variable [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

/-- The counit on a matrix coefficient is the ordinary evaluation pairing. -/
@[simp] theorem counit_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    Coalgebra.counit (R := k) (coeff F X φ x) = φ x :=
  evaluate_coeff F 1 X φ x

/-- The dual-basis expression for the coproduct is independent of the basis. -/
theorem comul_coeff_of_basis {ι : Type*} [Fintype ι] (X : C) (b : Basis ι k (F.obj X))
    (φ : Dual k (F.obj X)) (x : F.obj X) :
    comul F (coeff F X φ x) =
      ∑ i, coeff F X φ (b i) ⊗ₜ[k] coeff F X (b.coord i) x := by
  apply FiniteDual.tensor_ext (evaluate F) (evaluate F) (evaluate_ext F) (evaluate_ext F)
  intro a d
  rw [pair_comul, map_sum]
  simp only [FiniteDual.pair_tmul, evaluate_coeff]
  have eq := congrArg (φ.comp (a.asHom.app X).hom) (b.sum_repr ((d.asHom.app X).hom x))
  rw [map_sum] at eq
  simp only [map_smul, smul_eq_mul] at eq
  exact eq.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end Coalgebra

variable [MonoidalCategory C] [F.Monoidal]
    {ι κ : Type*} (X Y : C) (b : Basis ι k (F.obj X)) (c : Basis κ k (F.obj Y))

/-- The tensor product basis transported along the tensor comparison. -/
def tensorBasis : Basis (ι × κ) k (F.obj (X ⊗ Y)) :=
  (b.tensorProduct c).map (Functor.Monoidal.μIso F X Y).toLinearEquiv

theorem tensorBasis_apply (i : ι) (j : κ) :
    tensorBasis F X Y b c (i, j) = (μ F X Y).hom (b i ⊗ₜ[k] c j) := by
  rw [tensorBasis, Basis.map_apply, Basis.tensorProduct_apply]
  rfl

/-- The coordinates of the transported tensor basis are the product covectors. -/
theorem tensorBasis_coord (i : ι) (j : κ) :
    (tensorBasis F X Y b c).coord (i, j) = tensorForm F X Y (b.coord i) (c.coord j) := by
  apply tensorVector_ext F X Y
  intro x y
  rw [tensorForm_apply]
  let e := (Functor.Monoidal.μIso F X Y).toLinearEquiv
  change (b.tensorProduct c).repr (e.symm (e (x ⊗ₜ[k] y))) (i, j) = _
  rw [LinearEquiv.symm_apply_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl

variable [HasCoend (bifunctor F)]

/-- The unit of the coend algebra is dual to the counit of natural endomorphisms. -/
theorem evaluate_one (a : CategoryTheory.End F) : evaluate F a 1 = FiberEnd.counit k F a := by
  rw [one_eq_coeff, evaluate_coeff]
  rfl

variable [∀ X, FiniteDimensional k (F.obj X)]
local notation "Q" => Coend F

/-- The unit of the coend algebra is group-like. -/
theorem comul_unit : comul F 1 = (1 : Q ⊗[k] Q) := by
  apply FiniteDual.tensor_ext (evaluate F) (evaluate F) (evaluate_ext F) (evaluate_ext F)
  intro a d
  rw [pair_comul, Algebra.TensorProduct.one_def, FiniteDual.pair_tmul,
    evaluate_one, evaluate_one, evaluate_one, map_mul]

/-- Splitting the product coefficient in a tensor basis gives exactly the
product of the coproducts of the two factors. -/
theorem comul_coeff_mul_coeff (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y))
    (x : F.obj X) (y : F.obj Y) :
    comul F (coeff F X φ x * coeff F Y ψ y) = comul F (coeff F X φ x) * comul F (coeff F Y ψ y) := by
  let d := finBasis k (F.obj X)
  let e := finBasis k (F.obj Y)
  rw [coeff_mul_coeff, comul_coeff_of_basis F _ (tensorBasis F X Y d e),
    comul_coeff_of_basis F X d, comul_coeff_of_basis F Y e, Fintype.sum_prod_type,
    Finset.sum_mul]
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
    coeff_mul_coeff, tensorBasis_apply, tensorBasis_coord]

/-- EGNO §5.4. The matrix-coefficient coalgebra of a strong monoidal functor
with finite-dimensional fibers is a bialgebra. -/
instance bialgebra : Bialgebra k Q := by
  refine Bialgebra.mk' k Q ?_ ?_ (comul_unit F) ?_
  · change evaluate F 1 1 = 1
    rw [evaluate_one, map_one]
  · intro a d
    induction a using coeff_induction F with
    | zero => simp
    | add _ _ ha hb => simp only [add_mul, map_add, ha, hb]
    | pure X φ x =>
      induction d using coeff_induction F with
      | zero => simp
      | add _ _ ha hb => simp only [mul_add, map_add, ha, hb]
      | pure Y ψ y => rw [coeff_mul_coeff, counit_coeff, tensorForm_apply, counit_coeff, counit_coeff]
  · intro a d
    induction a using coeff_induction F with
    | zero => simp
    | add _ _ ha hb => simp only [add_mul, map_add, ha, hb]
    | pure X φ x =>
      induction d using coeff_induction F with
      | zero => simp
      | add _ _ ha hb => simp only [mul_add, map_add, ha, hb]
      | pure Y ψ y => exact comul_coeff_mul_coeff F X Y φ ψ x y

end CatLib.MatrixCoefficient
