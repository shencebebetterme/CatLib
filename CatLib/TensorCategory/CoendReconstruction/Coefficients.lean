/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:38:16 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendCoalgebra
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! # Matrix coefficients of a tensor product (EGNO §5.4)

Bilinear families satisfying the coefficient relation extend to the coend.
The tensorator transports pairs of covectors and vectors to a single fiber,
without any requirement that the source have finitely many simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)

section Coend
variable [HasCoend (bifunctor F)] {W : Type u} [AddCommGroup W] [Module k W]

/-- Descend a family of bilinear maps satisfying the relation (1.9). -/
def liftCoeff (g : ∀ X : C, Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] W)
    (h : ∀ (X Y : C) (f : X ⟶ Y) (φ : Dual k (F.obj Y)) (x : F.obj X),
      g X ((F.map f).hom.dualMap φ) x = g Y φ ((F.map f).hom x)) :
    Coend F →ₗ[k] W :=
  (coend.desc (F := bifunctor F) (X := ModuleCat.of k W)
    (fun X => ModuleCat.ofHom (TensorProduct.lift (g X)))
    (fun _ _ f => ModuleCat.hom_ext (TensorProduct.ext' (h _ _ f)))).hom

@[simp] theorem liftCoeff_coeff (g : ∀ X : C, Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] W)
    (h : ∀ (X Y : C) (f : X ⟶ Y) (φ : Dual k (F.obj Y)) (x : F.obj X),
      g X ((F.map f).hom.dualMap φ) x = g Y φ ((F.map f).hom x))
    (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    liftCoeff F g h (coeff F X φ x) = g X φ x := by
  unfold liftCoeff coeff
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, coend.ι_desc]
  rfl

/-- Prove an additive property by testing on single coefficients. Scalars can
be absorbed into their vector entries. -/
@[elab_as_elim] theorem coeff_induction {P : Coend F → Prop} (z : Coend F)
    (zero : P 0) (pure : ∀ X φ x, P (coeff F X φ x))
    (add : ∀ a b, P a → P b → P (a + b)) : P z := by
  let S : Submodule k (Coend F) :=
    { carrier := {a | ∀ r : k, P (r • a)}
      zero_mem' := fun r => by simpa using zero
      add_mem' := fun {a b} ha hb r => by rw [smul_add]; exact add _ _ (ha r) (hb r)
      smul_mem' := fun r a ha s => by rw [smul_smul]; exact ha _ }
  have eq : S.mkQ = 0 := by
    apply linear_ext F
    intro X φ x
    apply Submodule.Quotient.mk_eq_zero S |>.2
    intro r
    change P (r • bilinear F X φ x)
    rw [← map_smul]
    exact pure _ _ _
  have hz : z ∈ S := (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun eq z)
  simpa using (show ∀ r : k, P (r • z) from hz) 1

end Coend

variable [MonoidalCategory C] [F.Monoidal]

/-- Pure tensor vectors transported by the comparison of a monoidal functor. -/
def tensorVector (X Y : C) : F.obj X →ₗ[k] F.obj Y →ₗ[k] F.obj (X ⊗ Y) :=
  TensorProduct.curry (μ F X Y).hom

theorem tensorVector_apply (X Y : C) (x : F.obj X) (y : F.obj Y) :
    tensorVector F X Y x y = (μ F X Y).hom (x ⊗ₜ[k] y) := rfl

/-- The tensor product of covectors, pulled back along the inverse comparison. -/
def tensorForm (X Y : C) :
    Dual k (F.obj X) →ₗ[k] Dual k (F.obj Y) →ₗ[k] Dual k (F.obj (X ⊗ Y)) :=
  TensorProduct.curry ((δ F X Y).hom.dualMap ∘ₗ TensorProduct.dualDistrib k (F.obj X) (F.obj Y))

theorem tensorForm_eq (X Y : C) (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y)) :
    tensorForm F X Y φ ψ = FiniteDual.pair φ ψ ∘ₗ (δ F X Y).hom := by
  have eq : TensorProduct.dualDistrib k (F.obj X) (F.obj Y) (φ ⊗ₜ[k] ψ) =
      FiniteDual.pair φ ψ := TensorProduct.ext' fun _ _ => rfl
  exact congrArg (δ F X Y).hom.dualMap eq

@[simp] theorem tensorForm_apply (X Y : C) (φ : Dual k (F.obj X)) (ψ : Dual k (F.obj Y))
    (x : F.obj X) (y : F.obj Y) :
    tensorForm F X Y φ ψ ((μ F X Y).hom (x ⊗ₜ[k] y)) = φ x * ψ y := by
  rw [tensorForm_eq, LinearMap.comp_apply]
  exact congrArg (FiniteDual.pair φ ψ)
    ((Functor.Monoidal.μIso F X Y).toLinearEquiv.symm_apply_apply (x ⊗ₜ[k] y))

/-- Pure tensors transported to the product fiber detect all linear maps. -/
theorem tensorVector_ext {W : Type*} [AddCommGroup W] [Module k W] (X Y : C)
    {f g : F.obj (X ⊗ Y) →ₗ[k] W}
    (h : ∀ x y, f ((μ F X Y).hom (x ⊗ₜ[k] y)) = g ((μ F X Y).hom (x ⊗ₜ[k] y))) :
    f = g := by
  have eq : f.comp (μ F X Y).hom = g.comp (μ F X Y).hom := TensorProduct.ext' h
  apply LinearMap.ext
  intro v
  obtain ⟨t, rfl⟩ := (Functor.Monoidal.μIso F X Y).toLinearEquiv.surjective v
  exact LinearMap.congr_fun eq t

end CatLib.MatrixCoefficient
