/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:37:22 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendCoalgebra
public import Mathlib.CategoryTheory.Conj
public import Mathlib.RingTheory.Coalgebra.Equiv

/-! # Transport of the coend coalgebra (EGNO 1.9.15 and §1.10)

A natural isomorphism of fiber functors transports a matrix coefficient
by moving its vector forward and its covector backward. On the dual this
is conjugation of natural endomorphisms. Multiplicativity of conjugation
gives compatibility with the coproduct without choosing compatible bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Module TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C]
    {F G : C ⥤ ModuleCat.{u} k}

/-- Covariance in the vector and contravariance in the covector give a
natural map between the two bifunctors of coefficients. -/
def bifunctorMap (u : G ⟶ F) (v : F ⟶ G) : bifunctor F ⟶ bifunctor G where
  app X := {
    app Y := ModuleCat.ofHom (TensorProduct.map (u.app X.unop).hom.dualMap (v.app Y).hom)
    naturality Y Z f := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro φ x
      exact congrArg (fun p : F.obj Y ⟶ G.obj Z =>
        (u.app X.unop).hom.dualMap φ ⊗ₜ[k] p.hom x) (v.naturality f) }
  naturality X Y f := by
    apply NatTrans.ext
    funext Z
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ x
    exact congrArg (fun p : G.obj Y.unop ⟶ F.obj X.unop =>
      p.hom.dualMap φ ⊗ₜ[k] (v.app Z).hom x) (u.naturality f.unop).symm

variable [HasCoend (bifunctor F)] [HasCoend (bifunctor G)] (e : F ≅ G)

/-- The linear map on coends induced by a natural isomorphism. -/
def transport : Coend F →ₗ[k] Coend G := (coend.map (bifunctorMap e.inv e.hom)).hom

@[simp] theorem transport_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    transport e (coeff F X φ x) =
      coeff G X ((e.inv.app X).hom.dualMap φ) ((e.hom.app X).hom x) := by
  unfold transport coeff
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, coend.ι_map]
  rfl

/-- Transpose of transport on the coend is conjugation on endomorphisms. -/
theorem evaluate_transport (a : CategoryTheory.End G) (x : Coend F) :
    evaluate G a (transport e x) = evaluate F (e.symm.conj a) x := by
  suffices (evaluate G a) ∘ₗ transport e = evaluate F (e.symm.conj a) from
    LinearMap.congr_fun this x
  apply linear_ext F
  intro X φ y
  rw [LinearMap.comp_apply, transport_coeff, evaluate_coeff, evaluate_coeff]
  rfl

variable [∀ X, FiniteDimensional k (F.obj X)] [∀ X, FiniteDimensional k (G.obj X)]

/-- Duality between the coproduct and the product of endomorphisms,
extended from individual matrix coefficients to the whole coend. -/
theorem pair_comul (a b : CategoryTheory.End F) (x : Coend F) :
    FiniteDual.pair (evaluate F a) (evaluate F b) (comul F x) =
      evaluate F (a * b) x := by
  suffices FiniteDual.pair (evaluate F a) (evaluate F b) ∘ₗ comul F = evaluate F (a * b)
    from LinearMap.congr_fun this x
  apply linear_ext F
  intro X φ y
  rw [LinearMap.comp_apply, comul_coeff, ← splitCoeff_apply]
  exact splitCoeff_eval F a b X φ y

omit [∀ X, FiniteDimensional k (F.obj X)] [∀ X, FiniteDimensional k (G.obj X)] in
private theorem pair_map_transport (a b : CategoryTheory.End G) (z : Coend F ⊗[k] Coend F) :
    FiniteDual.pair (evaluate G a) (evaluate G b)
      (TensorProduct.map (transport e) (transport e) z) =
    FiniteDual.pair (evaluate F (e.symm.conj a)) (evaluate F (e.symm.conj b)) z := by
  induction z with
  | tmul x y => simp only [TensorProduct.map_tmul, FiniteDual.pair_tmul, evaluate_transport]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

omit [∀ X, FiniteDimensional k (G.obj X)] in
theorem transport_leftInverse : Function.LeftInverse (transport e.symm) (transport e) := by
  intro x
  apply evaluate_ext F
  intro a
  rw [evaluate_transport, evaluate_transport, Iso.self_symm_conj]

/-- Naturally isomorphic functors with finite-dimensional fibers have
isomorphic coend coalgebras. No exactness or faithfulness is required. -/
def coendCongr (e : F ≅ G) : Coend F ≃ₗc[k] Coend G where
  toLinearEquiv := { transport e with
    invFun := transport e.symm
    left_inv := transport_leftInverse e
    right_inv := transport_leftInverse e.symm }
  counit_comp := by
    apply LinearMap.ext
    intro x
    change evaluate G 1 (transport e x) = evaluate F 1 x
    rw [evaluate_transport, map_one]
  map_comp_comul := by
    apply LinearMap.ext
    intro x
    apply FiniteDual.tensor_ext (evaluate G) (evaluate G) (evaluate_ext G) (evaluate_ext G)
    intro a b
    change FiniteDual.pair (evaluate G a) (evaluate G b)
      (TensorProduct.map (transport e) (transport e) (comul F x)) =
        FiniteDual.pair (evaluate G a) (evaluate G b) (comul G (transport e x))
    rw [pair_map_transport, pair_comul, pair_comul, evaluate_transport, map_mul]

@[simp] theorem coendCongr_coeff (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    coendCongr e (coeff F X φ x) =
      coeff G X ((e.inv.app X).hom.dualMap φ) ((e.hom.app X).hom x) :=
  transport_coeff e X φ x

/-- The coalgebra transport on duals is conjugation. -/
theorem evaluate_coendCongr (a : CategoryTheory.End G) (x : Coend F) :
    evaluate G a (coendCongr e x) = evaluate F (e.symm.conj a) x :=
  evaluate_transport e a x

@[simp] theorem coendCongr_symm : (coendCongr e).symm = coendCongr e.symm := by
  apply CoalgEquiv.ext
  intro x
  rfl

@[simp] theorem coendCongr_refl :
    coendCongr (Iso.refl F) = CoalgEquiv.refl k (Coend F) := by
  apply CoalgEquiv.ext
  intro x
  apply evaluate_ext F
  intro a
  change evaluate F a (transport (Iso.refl F) x) = evaluate F a x
  rw [evaluate_transport]
  exact congrArg (fun b => evaluate F b x) (Iso.refl_conj a)

theorem coendCongr_trans {H : C ⥤ ModuleCat.{u} k}
    [HasCoend (bifunctor H)] [∀ X, FiniteDimensional k (H.obj X)] (f : G ≅ H) :
    coendCongr (e ≪≫ f) = (coendCongr e).trans (coendCongr f) := by
  apply CoalgEquiv.ext
  intro x
  apply evaluate_ext H
  intro a
  change evaluate H a (transport (e ≪≫ f) x) = evaluate H a (transport f (transport e x))
  rw [evaluate_transport, evaluate_transport, evaluate_transport]
  exact congrArg (fun b => evaluate F b x) (Iso.trans_conj f.symm e.symm a)

end CatLib.MatrixCoefficient
