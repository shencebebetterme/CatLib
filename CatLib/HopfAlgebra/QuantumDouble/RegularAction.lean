/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:09:45 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Tensor

/-! # The finite left regular representation

The regular representation represents the forgetful functor via evaluation
at the algebra unit. This is the starting point for the computation of
the quantum double in EGNO §7.14.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]

namespace FiniteModuleRep

/-- The left regular representation of a finite-dimensional algebra. -/
def regular : FiniteModuleRep k H where
  V := ModuleCat.of k H
  ρ := Algebra.lmul k H

@[simp] theorem regular_ρ_apply (a b : H) : (regular k H).ρ a b = a * b := rfl

end FiniteModuleRep

namespace QuantumDouble
open FiniteModuleRep

/-- Each intertwiner out of the regular representation is determined by
the image of the algebra unit. -/
theorem regular_apply {X : FiniteModuleRep k H} (f : regular k H ⟶ X) (h : H) :
    f.hom.hom h = X.ρ h (f.hom.hom (1 : H)) := by
  have e := f.comm h (1 : H)
  rwa [regular_ρ_apply, mul_one] at e

theorem eq_of_regular {X : FiniteModuleRep k H} {f g : regular k H ⟶ X}
    (he : f.hom.hom (1 : H) = g.hom.hom (1 : H)) : f = g := by
  refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (h : H) => ?_))
  rw [regular_apply k H f, regular_apply k H g, he]

/-- Evaluation at one is a linear equivalence, with inverse the orbit map. -/
def regularHomEquiv (X : FiniteModuleRep k H) : (regular k H ⟶ X) ≃ₗ[k] X.V where
  toFun f := f.hom.hom (1 : H)
  invFun x := ⟨ModuleCat.ofHom (X.eval x), fun a b => by
    change X.ρ (a * (show H from b)) x = X.ρ a (X.ρ b x)
    rw [map_mul]; rfl⟩
  left_inv f := hom_ext (ModuleCat.hom_ext (LinearMap.ext fun h => (regular_apply k H f h).symm))
  right_inv x := by change X.ρ 1 x = x; rw [map_one]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem regularHomEquiv_apply (X : FiniteModuleRep k H) (f : regular k H ⟶ X) :
    regularHomEquiv k H X f = f.hom.hom (1 : H) := rfl

@[simp] theorem regularHomEquiv_symm_apply (X : FiniteModuleRep k H) (x : X.V) (h : H) :
    ((regularHomEquiv k H X).symm x).hom.hom h = X.ρ h x := rfl

end QuantumDouble
end CatLib
