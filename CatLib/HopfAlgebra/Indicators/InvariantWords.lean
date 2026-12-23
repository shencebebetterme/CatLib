/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:23:20 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.BidualTrace
public import CatLib.TensorCategory.Pivotal.Cover.Indicator

/-! # Pivotal rotations on invariant tensors of representations -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory HopfAlgebra Coalgebra FusionCenter FusionCenter.PivotalPair
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "C" => FiniteModuleRep k H

variable (X : FiniteModuleRep k H)

def invariants : Submodule k X.V where
  carrier := {x | ∀ h : H, X.ρ h x = counit (R := k) h • x}
  zero_mem' h := by simp
  add_mem' hx hy h := by rw [map_add,hx,hy,smul_add]
  smul_mem' r x hx h := by rw [map_smul,hx,smul_comm]

def invariantEquiv : (𝟙_ (C) ⟶ X) ≃ₗ[k] X.invariants where
  toFun f := ⟨f.hom.hom (1 : k), fun h => (f.comm h (1 : k)).symm.trans
    (map_smul f.hom.hom (counit (R := k) h) (1 : k))⟩
  invFun x := ⟨ModuleCat.ofHom ((LinearMap.id (R := k) (M := k)).smulRight x.val), by
    intro h r
    change k at r
    change (counit (R := k) h * r) • x.val = X.ρ h (r • x.val)
    rw [map_smul,x.property,mul_smul,smul_comm]⟩
  left_inv f := hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _)))
  right_inv x := Subtype.ext (one_smul k _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (V : PivotalPair (FiniteModuleRep k H))

theorem rotate_tensor (f : 𝟙_ (C) ⟶ V.obj ⊗ X) :
    (rotate k V X f).hom.hom (1 : k) =
      (bidualAutomorphism V.lift).symm.toLinearMap.lTensor X.V
        (TensorProduct.comm k V.obj.V X.V (f.hom.hom (1 : k))) := by
  obtain ⟨g,rfl⟩ := exists_cup f
  rw [rotate_cup]
  let e := Module.evalEquiv k V.obj.V
  let b := (bidualAutomorphism V.lift).symm.toLinearMap
  change g.hom.hom.rTensor V.obj.V (V.lift.inv.hom.hom.lTensor (Module.Dual k V.obj.V)
      (coevaluation k (Module.Dual k V.obj.V) 1)) =
    b.lTensor X.V (TensorProduct.comm k V.obj.V X.V
      (g.hom.hom.lTensor V.obj.V (coevaluation k V.obj.V 1)))
  have h := LinearMap.congr_fun (coevaluation_dual (k := k) V.obj.V) 1
  refine Eq.trans ?_ ((congrArg (TensorProduct.map g.hom.hom b) h).trans
    (by
      simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
      generalize coevaluation k V.obj.V 1 = t
      induction t with
      | tmul x y => rfl
      | add x y hx hy => simp only [map_add,hx,hy]))
  simp only [LinearMap.comp_apply]
  generalize coevaluation k (Module.Dual k V.obj.V) 1 = t
  induction t with
  | tmul φ v =>
    change g.hom.hom φ ⊗ₜ[k] V.lift.inv.hom.hom v =
      g.hom.hom φ ⊗ₜ[k] V.lift.inv.hom.hom (e (e.symm v))
    rw [e.apply_symm_apply]
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Move the first factor to the end and apply the inverse pivotal
automorphism there. The empty suffix is the ground field. -/
def cyclicMap (m : ℕ) : Module.End k (tensorPowerObject V.obj (m+1)).V :=
  (PivotalPair.append V.obj m).hom.hom.hom ∘ₗ
    (bidualAutomorphism V.lift).symm.toLinearMap.lTensor (tensorPowerObject V.obj m).V ∘ₗ
      (TensorProduct.comm k V.obj.V (tensorPowerObject V.obj m).V).toLinearMap

local notation "W" => tensorPowerObject V.obj

theorem cyclic_step (m : ℕ) (f : 𝟙_ (C) ⟶ (W) (m+1)) :
    cyclicMap V m (f.hom.hom (1 : k)) =
      (PivotalPair.step k V m f).hom.hom (1 : k) := by
  rw [step_apply]
  change _ = (PivotalPair.append V.obj m).hom.hom.hom
    ((rotate k V ((W) m) f).hom.hom (1 : k))
  rw [rotate_tensor]
  rfl

def invariantRotation (m : ℕ) :
    ((W) (m+1)).invariants ≃ₗ[k] ((W) (m+1)).invariants :=
  ((invariantEquiv _).symm.trans (PivotalPair.step k V m)).trans (invariantEquiv _)

theorem invariantRotation_apply (m : ℕ) (x : ((W) (m+1)).invariants) :
    (invariantRotation V m x).val = cyclicMap V m x.val := by
  obtain ⟨f,rfl⟩ := (invariantEquiv _).surjective x
  simp only [invariantRotation,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (cyclic_step V m f).symm

theorem trace_invariantRotation (m : ℕ) (r : ℤ) :
    positive k V m r = LinearMap.trace k _ (invariantRotation V m ^ r).toLinearMap := by
  apply trace_winding (invariantEquiv _)
  intro f
  simp [invariantRotation]

end CatLib.FiniteModuleRep
