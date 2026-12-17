/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:52:29 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.TensorLegs
public import CatLib.HopfAlgebra.Quantum.TwistedQuasitriangular

/-! # Crossing two H-modules by the action of a universal R-matrix -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

/-- The permutation after the action of a two-tensor. -/
def cross (X Y : ModuleRep k H) (r : H ⊗[k] H) : (X.V ⊗[k] Y.V) →ₗ[k] (Y.V ⊗[k] X.V) :=
  (TensorProduct.comm k X.V Y.V).toLinearMap.comp (X.tensorAction Y r)

theorem cross_add (X Y : ModuleRep k H) (p q : H ⊗[k] H) :
    cross X Y (p+q) = cross X Y p + cross X Y q := by simp [cross, LinearMap.comp_add]

@[simp] theorem cross_tmul (X Y : ModuleRep k H) (a b : H) (x : X.V) (y : Y.V) :
    cross X Y (a ⊗ₜ[k] b) (x ⊗ₜ[k] y) = Y.ρ b y ⊗ₜ[k] X.ρ a x := rfl

theorem swap_action (X Y : ModuleRep k H) (p : H ⊗[k] H) (t : X.V ⊗[k] Y.V) :
    TensorProduct.comm k X.V Y.V (X.tensorAction Y p t) =
      Y.tensorAction X (Algebra.TensorProduct.comm k H H p) (TensorProduct.comm k X.V Y.V t) := by
  suffices e : cross X Y p = (Y.tensorAction X (Algebra.TensorProduct.comm k H H p)).comp
      (TensorProduct.comm k X.V Y.V).toLinearMap from LinearMap.congr_fun e t
  refine TensorProduct.ext' fun x y => ?_
  induction p with
  | tmul a b => rfl
  | add a b ha hb =>
    simp only [cross_add, map_add, LinearMap.add_comp, LinearMap.add_apply, ha, hb]

theorem cross_natural {X Y X' Y' : ModuleRep k H} (r : H ⊗[k] H) (f : X ⟶ X') (g : Y ⟶ Y') :
    (cross X' Y' r).comp (TensorProduct.map (linear f).hom (linear g).hom) =
      (TensorProduct.map (linear g).hom (linear f).hom).comp (cross X Y r) := by
  refine TensorProduct.ext' fun x y => ?_
  induction r with
  | tmul a b =>
    change Y'.ρ b ((linear g).hom y) ⊗ₜ[k] X'.ρ a ((linear f).hom x) =
      (linear g).hom (Y.ρ b y) ⊗ₜ[k] (linear f).hom (X.ρ a x)
    rw [comm, comm]
  | add a b ha hb =>
    simp only [cross_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply, ha, hb]

end CatLib.ModuleRep
