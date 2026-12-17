/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:45:38 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.Invariance
public import CatLib.TensorCategory.CoendReconstruction.Bialgebra

/-! # Monoidal equivalence preserves the coend bialgebra (EGNO 5.4.1) -/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory FiberEnd
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ ModuleCat.{u} k) (G : D ⥤ ModuleCat.{u} k)
    [HasCoend (bifunctor F)] [HasCoend (bifunctor G)] [∀ X, FiniteDimensional k (F.obj X)]
    [∀ X, FiniteDimensional k (G.obj X)] (E : C ≌ D) (i : F ≅ E.functor ⋙ G)

omit [HasCoend (bifunctor F)] [HasCoend (bifunctor G)]
  [∀ X, FiniteDimensional k (F.obj X)] [∀ X, FiniteDimensional k (G.obj X)] in
theorem pair_transport {X Y : C} (φ : Module.Dual k (F.obj X)) (ψ : Module.Dual k (F.obj Y))
    (z : F.obj X ⊗[k] F.obj Y) :
    FiniteDual.pair ((i.inv.app X).hom.dualMap φ) ((i.inv.app Y).hom.dualMap ψ)
        ((i.hom.app X ⊗ₘ i.hom.app Y).hom z) = FiniteDual.pair φ ψ z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change φ ((i.app X).toLinearEquiv.symm ((i.app X).toLinearEquiv x)) *
      ψ ((i.app Y).toLinearEquiv.symm ((i.app Y).toLinearEquiv y)) = φ x * ψ y
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [G.Monoidal]
    [E.functor.Monoidal] [i.hom.IsMonoidal]

omit [∀ X, FiniteDimensional k (F.obj X)] in
/-- Compare the two tensorators by pairing against an arbitrary natural endomorphism. -/
theorem pushCoeff_mul_coeff (X Y : C) (φ : Module.Dual k (F.obj X)) (ψ : Module.Dual k (F.obj Y))
    (x : F.obj X) (y : F.obj Y) :
    pushCoeff F G E i (coeff F X φ x * coeff F Y ψ y) =
      pushCoeff F G E i (coeff F X φ x) * pushCoeff F G E i (coeff F Y ψ y) := by
  apply evaluate_ext G
  intro a
  rw [evaluate_pushCoeff, pushCoeff_coeff, pushCoeff_coeff, coeff_mul_coeff, coeff_mul_coeff,
    evaluate_coeff, evaluate_coeff, tensorForm_eq, tensorForm_eq, LinearMap.comp_apply,
    LinearMap.comp_apply]
  let p := FiniteDual.pair ((i.inv.app X).hom.dualMap φ) ((i.inv.app Y).hom.dualMap ψ)
  have t := congrArg (fun f => p (ModuleCat.Hom.hom f (x ⊗ₜ[k] y)))
    (pullback_conjugation k F G E i a X Y)
  exact (pair_transport F G E i φ ψ _).symm.trans t

omit [∀ X, FiniteDimensional k (F.obj X)] in
theorem pushCoeff_mul (x y : Coend F) :
    pushCoeff F G E i (x * y) = pushCoeff F G E i x * pushCoeff F G E i y := by
  induction x using coeff_induction F with
  | zero => simp
  | add _ _ hx hy => simp only [add_mul, map_add, hx, hy]
  | pure X φ x =>
    induction y using coeff_induction F with
    | zero => simp
    | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]
    | pure Y ψ y => exact pushCoeff_mul_coeff F G E i X Y φ ψ x y

/-- The algebra and coalgebra isomorphisms have the same underlying coefficient map. -/
def pushBialgEquiv : Coend F ≃ₐc[k] Coend G where
  toCoalgEquiv := pushEquiv F G E i
  map_mul' := pushCoeff_mul F G E i

end CatLib.MatrixCoefficient
