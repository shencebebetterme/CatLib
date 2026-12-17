/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:31:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Coopposite
public import CatLib.HopfAlgebra.ComoduleTensor.Colinear

/-! # Left comodules as right comodules of the coopposite

A left coaction of `K` is equivalently a right coaction of `Coopposite K`.
The latter convention lets us use the existing category of rational modules
and its linear, abelian and monoidal structures.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Coalgebra TensorProduct
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

section Coactions

variable {k K V : Type*} [Field k] [AddCommGroup K] [Module k K] [Coalgebra k K]
    [AddCommGroup V] [Module k V]

/-- Move the coefficient of a right coaction of the coopposite to the left. -/
def RightCoaction.ofCoopposite (ρ : RightCoaction k (Coopposite K) V) : LeftCoaction k K V where
  coact := (TensorProduct.comm k V K).toLinearMap ∘ₗ ρ.coact
  coassoc := by
    refine LinearMap.ext fun x => ?_
    let f : V →ₗ[k] V ⊗[k] K := ρ.coact
    have h := (Coopposite.reverse_coassoc_iff f
      ((TensorProduct.comm k K K).toLinearMap ∘ₗ comul (R := k)) x).mp
      (LinearMap.congr_fun ρ.coassoc x)
    rw [TensorProduct.comm_comp_comm_assoc] at h
    exact h
  counit := by
    refine LinearMap.ext fun x => ?_
    let f : V →ₗ[k] V ⊗[k] K := ρ.coact
    have h : (Coalgebra.counit (R := k)).lTensor V (f x) = x ⊗ₜ[k] (1 : k) :=
      LinearMap.congr_fun ρ.counit x
    change (Coalgebra.counit (R := k)).rTensor V (TensorProduct.comm k V K (f x)) = (1 : k) ⊗ₜ[k] x
    rw [LinearMap.rTensor, TensorProduct.map_comm, ← LinearMap.lTensor, h, comm_tmul]

/-- Move the coefficient of a left coaction to the right, reversing the coproduct. -/
def LeftCoaction.toCoopposite (ρ : LeftCoaction k K V) : RightCoaction k (Coopposite K) V where
  coact := (TensorProduct.comm k K V).toLinearMap ∘ₗ ρ.coact
  coassoc := by
    refine LinearMap.ext fun x => ?_
    exact (Coopposite.reverse_coassoc_iff ((TensorProduct.comm k K V).toLinearMap ∘ₗ ρ.coact)
      ((TensorProduct.comm k K K).toLinearMap ∘ₗ comul (R := k)) x).mpr (by
        rw [TensorProduct.comm_comp_comm_assoc, TensorProduct.comm_comp_comm_assoc,
          LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_comm]
        exact LinearMap.congr_fun ρ.coassoc x)
  counit := by
    refine LinearMap.ext fun x => ?_
    have h : (Coalgebra.counit (R := k)).rTensor V (ρ.coact x) = (1 : k) ⊗ₜ[k] x :=
      LinearMap.congr_fun ρ.counit x
    change (Coalgebra.counit (R := k)).lTensor V (TensorProduct.comm k K V (ρ.coact x)) =
      x ⊗ₜ[k] (1 : k)
    rw [LinearMap.lTensor, TensorProduct.map_comm, ← LinearMap.rTensor, h, comm_tmul]

@[simp] theorem LeftCoaction.ofCoopposite_toCoopposite (ρ : LeftCoaction k K V) :
    ρ.toCoopposite.ofCoopposite = ρ := by
  cases ρ
  simp [LeftCoaction.toCoopposite, RightCoaction.ofCoopposite, TensorProduct.comm_comp_comm_assoc]

@[simp] theorem RightCoaction.toCoopposite_ofCoopposite (ρ : RightCoaction k (Coopposite K) V) :
    ρ.ofCoopposite.toCoopposite = ρ := by
  cases ρ
  simp [LeftCoaction.toCoopposite, RightCoaction.ofCoopposite, TensorProduct.comm_comp_comm_assoc]

/-- No coactions are lost or added when passing to the coopposite. -/
def LeftCoaction.cooppositeEquiv :
    LeftCoaction k K V ≃ RightCoaction k (Coopposite K) V where
  toFun := LeftCoaction.toCoopposite
  invFun := RightCoaction.ofCoopposite
  left_inv := LeftCoaction.ofCoopposite_toCoopposite
  right_inv := RightCoaction.toCoopposite_ofCoopposite

end Coactions

namespace FiniteRightComodule

universe u
variable {k K : Type u} [Field k] [AddCommGroup K] [Module k K] [Coalgebra k K]
    {X Y : FiniteRightComodule k (Coopposite K)}

/-- The left coaction on a finite-dimensional right comodule of the coopposite. -/
def leftCoaction (X : FiniteRightComodule k (Coopposite K)) : LeftCoaction k K X.obj :=
  X.coaction.ofCoopposite

/-- In the original coefficient vector space the coaction is simply the flip. -/
theorem leftCoaction_apply (X : FiniteRightComodule k (Coopposite K)) (x : X.obj) :
    X.leftCoaction.coact x =
      (Coopposite.equiv k K).toLinearMap.rTensor X.obj
        (TensorProduct.comm k X.obj (Coopposite K) (X.coaction.coact x)) := by
  change TensorProduct.comm k X.obj (Coopposite K) (X.coaction.coact x) =
    (LinearMap.id : Coopposite K →ₗ[k] Coopposite K).rTensor X.obj
      (TensorProduct.comm k X.obj (Coopposite K) (X.coaction.coact x))
  simp

/-- Colinearity is independent of the choice of right or left convention. -/
theorem left_colinear_iff (f : X.obj →ₗ[k] Y.obj) :
    (∀ x, f.lTensor K (X.leftCoaction.coact x) = Y.leftCoaction.coact (f x)) ↔
      RightCoaction.IsColinear X.coaction Y.coaction f := by
  change (∀ x, f.lTensor (Coopposite K)
    (TensorProduct.comm k X.obj (Coopposite K) (X.coaction.coact x)) =
    TensorProduct.comm k Y.obj (Coopposite K) (Y.coaction.coact (f x))) ↔ _
  simp only [LinearMap.lTensor, TensorProduct.map_comm,
    (TensorProduct.comm k Y.obj (Coopposite K)).injective.eq_iff]
  rfl

theorem map_leftCoact (f : X ⟶ Y) (x : X.obj) :
    (linear f).lTensor K (X.leftCoaction.coact x) = Y.leftCoaction.coact (linear f x) :=
  (left_colinear_iff (X := X) (Y := Y) (linear f)).mpr (map_coact f) x

/-- Construct a morphism by checking left colinearity. -/
def leftHomMk (f : X.obj →ₗ[k] Y.obj)
    (h : ∀ x, f.lTensor K (X.leftCoaction.coact x) = Y.leftCoaction.coact (f x)) : X ⟶ Y :=
  homMk f ((left_colinear_iff (X := X) (Y := Y) f).mp h)

@[simp] theorem linear_leftHomMk (f : X.obj →ₗ[k] Y.obj) (h) :
    linear (leftHomMk (X := X) (Y := Y) f h) = f := rfl

/-- A linear equivalence preserving the displayed left coactions gives
an isomorphism in the comodule category. -/
def leftIsoMk (e : X.obj ≃ₗ[k] Y.obj)
    (h : ∀ x, e.toLinearMap.lTensor K (X.leftCoaction.coact x) = Y.leftCoaction.coact (e x)) :
    X ≅ Y :=
  isoMk e ((left_colinear_iff (X := X) (Y := Y) e.toLinearMap).mp h)

end FiniteRightComodule

namespace LeftCoaction

universe u
variable {k K V : Type u} [Field k] [AddCommGroup K] [Module k K] [Coalgebra k K]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : LeftCoaction k K V)

/-- Bundling a left coaction as a right comodule of the coopposite recovers
the original left coaction under the usual linear identification. -/
theorem underlyingEquiv_leftCoact (x : ρ.toCoopposite.toFiniteRightComodule.obj) :
    ρ.toCoopposite.underlyingEquiv.toLinearMap.lTensor K
      (ρ.toCoopposite.toFiniteRightComodule.leftCoaction.coact x) =
    ρ.coact (ρ.toCoopposite.underlyingEquiv x) := by
  let e := ρ.toCoopposite.underlyingEquiv
  let X := ρ.toCoopposite.toFiniteRightComodule
  change e.toLinearMap.lTensor (Coopposite K)
      (TensorProduct.comm k X.obj (Coopposite K) (X.coaction.coact x)) = _
  rw [LinearMap.lTensor, TensorProduct.map_comm, ← LinearMap.rTensor]
  have h : e.toLinearMap.rTensor (Coopposite K) (X.coaction.coact x) =
      ρ.toCoopposite.coact (e x) := ρ.toCoopposite.underlyingEquiv_coact x
  rw [h]
  exact TensorProduct.comm_comm k V K (ρ.coact (e x))

end LeftCoaction
end CatLib
