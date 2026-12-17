/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:44:09 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.BidualTrace
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Pivotal structures from group-like elements implementing the antipode square -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Module TensorProduct HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "C" => FiniteModuleRep k H
variable (p : Hˣ) (hp : ∀ a : H, antipode k (antipode k a) = p.val * a * p.inv)
include hp in
def pivotComponent (X : C) : X ≅ (doubleDual C).obj X := by
  let e := (LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map X.ρ.toMonoidHom p)).trans (Module.evalEquiv k X.V)
  apply isoMk e.toModuleIso
  intro a x
  apply LinearMap.ext
  intro φ
  change Dual k X.V at φ
  change φ (X.ρ p.val (X.ρ a x)) = φ (X.ρ (antipode k (antipode k a)) (X.ρ p.val x))
  rw [hp]
  apply congrArg φ
  change (X.ρ p.val * X.ρ a) x = (X.ρ (p.val * a * p.inv) * X.ρ p.val) x
  simp [← map_mul,mul_assoc]
theorem pivotComponent_apply (X : C) (x : X.V) :
    (pivotComponent p hp X).hom.hom.hom x = Module.evalEquiv k X.V (X.ρ p.val x) := rfl
def pivotNatIso : 𝟭 C ≅ doubleDual C :=
  NatIso.ofComponents (pivotComponent p hp) (fun {X Y} f ↦ by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro φ
    change Dual k Y.V at φ
    change φ (Y.ρ p.val (f.hom.hom x)) = (show Dual k (Dual k Y.V) from
      (rightAdjointMate (rightAdjointMate f)).hom.hom (Module.evalEquiv k X.V (X.ρ p.val x))) φ
    refine Eq.trans ?_ (rightAdjointMate_apply (rightAdjointMate f) (Module.evalEquiv k X.V (X.ρ p.val x)) φ).symm
    change φ (Y.ρ p.val (f.hom.hom x)) = (show Dual k X.V from (rightAdjointMate f).hom.hom φ) (X.ρ p.val x)
    exact ((rightAdjointMate_apply f φ (X.ρ p.val x)).trans (congrArg φ (f.comm p.val x))).symm)
private theorem dualTensor_apply (X Y : C) (φ : Dual k X.V) (ψ : Dual k Y.V) (x : X.V) (y : Y.V) :
    (show Dual k (X.V ⊗[k] Y.V) from (rightDualTensorIso X Y).inv.hom.hom (ψ ⊗ₜ[k] φ)) (x ⊗ₜ[k] y) =
      φ x * ψ y := by
  have hh := rightDualIso_evaluation (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))
    (HasRightDual.exact (X := X ⊗ Y))
  have he := congrArg (fun f ↦ f.hom.hom ((ψ ⊗ₜ[k] φ) ⊗ₜ[k] (x ⊗ₜ[k] y))) hh
  change (show Dual k (X.V ⊗[k] Y.V) from (rightDualTensorIso X Y).inv.hom.hom (ψ ⊗ₜ[k] φ)) (x ⊗ₜ[k] y) = _ at he
  rw [he]
  change ψ ((φ x) • y) = _
  simp
private theorem doubleDualTensor_eval (X Y : C) (x : X.V) (y : Y.V) :
    (doubleDualTensor X Y).hom.hom.hom ((Module.evalEquiv k X.V x) ⊗ₜ[k] (Module.evalEquiv k Y.V y)) =
      Module.evalEquiv k (X.V ⊗[k] Y.V) (x ⊗ₜ[k] y) := by
  apply LinearMap.ext
  intro φ
  change Dual k (X.V ⊗[k] Y.V) at φ
  let d := rightDualTensorIso X Y
  obtain ⟨z,rfl⟩ := ((forget k H).mapIso d).symm.toLinearEquiv.surjective φ
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | tmul ψ φ =>
    let z := (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv.hom.hom
      ((Module.evalEquiv k X.V x) ⊗ₜ[k] (Module.evalEquiv k Y.V y))
    have eq := rightAdjointMate_apply d.hom z (d.inv.hom.hom (ψ ⊗ₜ[k] φ))
    have cancel : d.hom.hom.hom (d.inv.hom.hom (ψ ⊗ₜ[k] φ)) = ψ ⊗ₜ[k] φ :=
      congrArg (fun f ↦ f.hom.hom (ψ ⊗ₜ[k] φ)) d.inv_hom_id
    rw [cancel] at eq
    exact eq.trans ((dualTensor_apply (Yᘁ : C) (Xᘁ : C) _ _ _ _).trans (by
      exact (mul_comm _ _).trans (dualTensor_apply X Y φ ψ x y).symm))
def pivotalOfGroupLike (g : IsGroupLikeElem k p.val) : PivotalStructure C where
  iso := pivotNatIso p hp
  tensor X Y := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change Module.evalEquiv k (X.V ⊗[k] Y.V) ((tensor X Y).ρ p.val (x ⊗ₜ[k] y)) =
      (doubleDualTensor X Y).hom.hom.hom ((Module.evalEquiv k X.V (X.ρ p.val x)) ⊗ₜ[k]
        (Module.evalEquiv k Y.V (Y.ρ p.val y)))
    rw [tensor_ρ_apply_tmul, g.comul_eq_tmul_self, TensorProduct.map_tmul, doubleDualTensor_eval]
    rfl
theorem pivotalOfGroupLike_apply (g : IsGroupLikeElem k p.val) (X : C) (x : X.V) :
    ((pivotalOfGroupLike p hp g).iso.hom.app X).hom.hom x = Module.evalEquiv k X.V (X.ρ p.val x) := rfl
end CatLib.FiniteModuleRep
