/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:43:57 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Invariance
public import CatLib.TensorCategory.CoendReconstruction.Coefficients
public import CatLib.HopfAlgebra.CoendCongr

/-! # Transport of matrix coefficients across an equivalence

The dual map is the pullback of natural endomorphisms. In particular the
coefficient map is bijective, even if the two coends are infinite dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits FiberEnd
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ ModuleCat.{u} k) (G : D ⥤ ModuleCat.{u} k)
    [HasCoend (bifunctor F)] [HasCoend (bifunctor G)] [∀ X, FiniteDimensional k (F.obj X)]
    [∀ X, FiniteDimensional k (G.obj X)] (E : C ≌ D) (i : F ≅ E.functor ⋙ G)

/-- Transport one pair of vectors and covectors across the fiber isomorphism. -/
def pushPair (X : C) : Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] Coend G :=
  LinearMap.compl₂ ((bilinear G (E.functor.obj X)).comp (i.inv.app X).hom.dualMap)
    (i.hom.app X).hom

omit [∀ X, FiniteDimensional k (F.obj X)] [∀ X, FiniteDimensional k (G.obj X)] in
theorem evaluate_pushPair (a : End G) (X : C) (φ : Module.Dual k (F.obj X)) (x : F.obj X) :
    evaluate G a (pushPair F G E i X φ x) =
      evaluate F (pullback k F G E i a) (coeff F X φ x) := by
  change evaluate G a (coeff G (E.functor.obj X) ((i.inv.app X).hom.dualMap φ)
    ((i.hom.app X).hom x)) = _
  rw [evaluate_coeff, evaluate_coeff]
  rfl

/-- The relation on the source coend is preserved by naturality. -/
def pushCoeff : Coend F →ₗ[k] Coend G :=
  liftCoeff F (pushPair F G E i) (by
    intro X Y f φ x
    apply evaluate_ext G
    intro a
    rw [evaluate_pushPair, evaluate_pushPair, relation])

omit [∀ X, FiniteDimensional k (F.obj X)] in
theorem pushCoeff_coeff (X : C) (φ : Module.Dual k (F.obj X)) (x : F.obj X) :
    pushCoeff F G E i (coeff F X φ x) =
      coeff G (E.functor.obj X) ((i.inv.app X).hom.dualMap φ) ((i.hom.app X).hom x) := by
  rw [pushCoeff, liftCoeff_coeff]
  rfl

omit [∀ X, FiniteDimensional k (F.obj X)] in
theorem evaluate_pushCoeff (a : End G) (z : Coend F) :
    evaluate G a (pushCoeff F G E i z) = evaluate F (pullback k F G E i a) z := by
  induction z using coeff_induction F with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | pure X φ x => rw [pushCoeff, liftCoeff_coeff, evaluate_pushPair]

theorem pushCoeff_bijective : Function.Bijective (pushCoeff F G E i) := by
  apply LinearMap.dualMap_bijective_iff.mp
  let e := ((endEquivDual G).symm.trans (pullback k F G E i).toLinearEquiv).trans
    (endEquivDual F)
  have h : (pushCoeff F G E i).dualMap = e.toLinearMap := by
    refine LinearMap.ext fun l => LinearMap.ext fun z => ?_
    obtain ⟨a, rfl⟩ := (endEquivDual G).surjective l
    simp only [e, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact evaluate_pushCoeff F G E i a z
  rw [h]
  exact e.bijective

omit [∀ X, FiniteDimensional k (F.obj X)] in
theorem pair_pushCoeff (a b : End G) (z : Coend F ⊗[k] Coend F) :
    FiniteDual.pair (evaluate G a) (evaluate G b)
        (TensorProduct.map (pushCoeff F G E i) (pushCoeff F G E i) z) =
      FiniteDual.pair (evaluate F (pullback k F G E i a))
        (evaluate F (pullback k F G E i b)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [TensorProduct.map_tmul, FiniteDual.pair_tmul, evaluate_pushCoeff]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- The isomorphism of coend coalgebras induced by the equivalence. -/
def pushEquiv : Coend F ≃ₗc[k] Coend G where
  toLinearEquiv := LinearEquiv.ofBijective _ (pushCoeff_bijective F G E i)
  counit_comp := by
    refine LinearMap.ext fun z => ?_
    change evaluate G 1 (pushCoeff F G E i z) = evaluate F 1 z
    rw [evaluate_pushCoeff, map_one]
  map_comp_comul := by
    refine LinearMap.ext fun z => ?_
    apply FiniteDual.tensor_ext (evaluate G) (evaluate G) (evaluate_ext G) (evaluate_ext G)
    intro a b
    change FiniteDual.pair _ _ (TensorProduct.map (pushCoeff F G E i) (pushCoeff F G E i)
      (comul F z)) = FiniteDual.pair _ _ (comul G (pushCoeff F G E i z))
    rw [pair_pushCoeff, pair_comul, pair_comul, evaluate_pushCoeff, map_mul]

end CatLib.MatrixCoefficient
