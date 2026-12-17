/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:01:49 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MatrixCoefficientCoend
public import CatLib.HopfAlgebra.FiniteDualCoalgebra

/-! # The coend coalgebra (EGNO §1.10)

Insert a dual basis between the two entries of a matrix coefficient.
Testing against natural endomorphisms turns this formula into composition.
In particular the formula descends through the coend relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Module TensorProduct Opposite
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
  [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

local notation "E" => CategoryTheory.End F
local notation "Q" => Coend F
local notation "basis" => Module.finBasis k

/-- Matrix coefficients are linear in each variable. -/
def bilinear (X : C) : Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] Q :=
  TensorProduct.curry (coend.ι (bifunctor F) X).hom

/-- Functionals arising from natural endomorphisms separate coefficients. -/
theorem evaluate_ext (x y : Q) (h : ∀ a : E, evaluate F a x = evaluate F a y) : x = y := by
  apply (Module.Free.chooseBasis k Q).eval_injective
  apply LinearMap.ext
  intro l
  obtain ⟨a, rfl⟩ := (endEquivDual F).surjective l
  exact h a

/-- Coproduct on the matrix coefficients of a single fiber. -/
def splitCoeff (X : C) :
    ((bifunctor F).obj (op X)).obj X ⟶ ModuleCat.of k (Q ⊗[k] Q) :=
  let b := basis (F.obj X)
  ModuleCat.ofHom (∑ i, TensorProduct.map ((bilinear F X).flip (b i)) (bilinear F X (b.coord i)))

theorem splitCoeff_apply (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    (splitCoeff F X).hom (φ ⊗ₜ[k] x) =
      ∑ i, coeff F X φ (basis (F.obj X) i) ⊗ₜ[k] coeff F X ((basis (F.obj X)).coord i) x := by
  simp only [splitCoeff, ModuleCat.hom_ofHom, LinearMap.sum_apply]
  rfl

/-- Splitting a matrix coefficient is dual to multiplying natural transformations. -/
theorem splitCoeff_eval (a b : E) (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    FiniteDual.pair (evaluate F a) (evaluate F b) ((splitCoeff F X).hom (φ ⊗ₜ[k] x)) =
      evaluate F (a * b) (coeff F X φ x) := by
  rw [splitCoeff_apply, map_sum]
  simp only [FiniteDual.pair_tmul, evaluate_coeff]
  let t := basis (F.obj X)
  let f := φ.comp (a.asHom.app X).hom
  have eq := congrArg f (t.sum_repr ((b.asHom.app X).hom x))
  rw [map_sum] at eq
  simp only [map_smul, smul_eq_mul] at eq
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq
  exact mul_comm _ _

/-- The coproduct is independent of representatives of the coend. -/
def comul : Q →ₗ[k] Q ⊗[k] Q :=
  (coend.desc (F := bifunctor F) (splitCoeff F) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ x
    apply FiniteDual.tensor_ext (evaluate F) (evaluate F) (evaluate_ext F) (evaluate_ext F)
    intro a b
    change FiniteDual.pair _ _ ((splitCoeff F X).hom ((F.map f).hom.dualMap φ ⊗ₜ[k] x)) =
      FiniteDual.pair _ _ ((splitCoeff F Y).hom (φ ⊗ₜ[k] (F.map f).hom x))
    rw [splitCoeff_eval, splitCoeff_eval, relation])).hom

theorem comul_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    comul F (coeff F X φ x) =
      ∑ i, coeff F X φ (basis (F.obj X) i) ⊗ₜ[k] coeff F X ((basis (F.obj X)).coord i) x := by
  unfold comul coeff
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, coend.ι_desc]
  exact splitCoeff_apply F X φ x

/-- EGNO (1.9) with coproduct dual to composition and counit dual to the identity. -/
instance coalgebra : Coalgebra k Q where
  comul := comul F
  counit := evaluate F 1
  coassoc := by
    apply linear_ext F
    intro X φ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comul_coeff, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, sum_tmul, tmul_sum, assoc_tmul]
    rw [Finset.sum_comm]
  rTensor_counit_comp_comul := by
    apply linear_ext F
    intro X φ x
    apply (TensorProduct.lid k Q).injective
    simp only [LinearMap.comp_apply, comul_coeff, map_sum, LinearMap.rTensor_tmul,
      evaluate_coeff, lid_tmul, TensorProduct.mk_apply, one_smul]
    let t := basis (F.obj X)
    have eq := congrArg ((bilinear F X).flip x) (t.sum_dual_apply_smul_coord φ)
    simp only [map_sum, map_smul] at eq
    exact eq
  lTensor_counit_comp_comul := by
    apply linear_ext F
    intro X φ x
    apply (TensorProduct.rid k Q).injective
    simp only [LinearMap.comp_apply, comul_coeff, map_sum, LinearMap.lTensor_tmul,
      evaluate_coeff, rid_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, one_smul]
    have eq := congrArg (bilinear F X φ) ((basis (F.obj X)).sum_repr x)
    simp only [map_sum, map_smul] at eq
    exact eq

end CatLib.MatrixCoefficient
