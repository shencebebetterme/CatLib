/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:34:20 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.FreeTensor

/-! # Coordinates on the central comonad of a representation category -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local instance repRigid : RigidCategory (FiniteModuleRep k H) :=
  FiniteModuleRep.rigidCategory (finite_antipode_bijective k H)

local instance repFiniteTensor : FiniteTensorCategory k (FiniteModuleRep k H) :=
  FiniteModuleRep.finiteTensorCategory (finite_antipode_bijective k H)

open QuantumDouble
variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)}
  (a : Center.forget _ ⊣ I) (D : FiniteModuleRep k H)

/-- The H-valued matrix coefficient of a central representation. -/
def symbol (Z : Center (FiniteModuleRep k H)) (p : Z.1.V →ₗ[k] k) : Z.1.V →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ p.lTensor H ∘ₗ coaction k H Z

/-- The symbol on induction uses the adjunction counit as coefficient. -/
def coord (d : D.V ≃ₗ[k] k) : (I.obj D).1.V →ₗ[k] H :=
  symbol k H (I.obj D) (d.toLinearMap ∘ₗ (a.counit.app D).hom.hom)

variable (d : D.V ≃ₗ[k] k)

theorem evaluate (X : FiniteModuleRep k H) (z : (I.obj D).1.V) (x : X.V) :
    (((I.obj D).2.β X).hom ≫ X ◁ a.counit.app D).hom.hom (z ⊗ₜ[k] x) =
      X.ρ (coord k H a D d z) x ⊗ₜ[k] d.symm 1 := by
  change (a.counit.app D).hom.hom.lTensor X.V
    (((I.obj D).2.β X).hom.hom.hom (z ⊗ₜ[k] x)) = X.eval x _ ⊗ₜ[k] _
  rw [beta_apply]
  unfold coord symbol
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  generalize coaction k H (I.obj D) z = t
  induction t with
  | tmul h b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, TensorProduct.rid_tmul, LinearEquiv.coe_toLinearMap, map_smul,
      TensorProduct.smul_tmul]
    rw [← map_smul d.symm, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    rfl
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

private def family (h : H) : tensorLeft (regular k H) ⟶ tensorRight D where
  app X := extend k H X (X ⊗ D)
    ((TensorProduct.mk k X.V D.V).flip (d.symm 1) ∘ₗ X.ρ h)
  naturality X Y f := by
    apply free_ext k H X (Y ⊗ D)
    intro x
    change (extend k H Y (Y ⊗ D) _).hom.hom ((1 : H) ⊗ₜ[k] f.hom.hom x) =
      f.hom.hom.rTensor D.V ((extend k H X (X ⊗ D) _).hom.hom ((1 : H) ⊗ₜ[k] x))
    rw [extend_apply, extend_apply]
    change Y.ρ h (f.hom.hom x) ⊗ₜ[k] d.symm 1 = f.hom.hom (X.ρ h x) ⊗ₜ[k] d.symm 1
    rw [f.comm]

theorem coord_bijective : Function.Bijective (coord k H a D d) := by
  let E := (regularHomEquiv k H (I.obj D).1).symm.trans
    (CentralEnd.inductionHomEquiv k a (regular k H) D)
  have test (z : (I.obj D).1.V) (X : FiniteModuleRep k H) (x : X.V) :
      ((E z).app X).hom.hom ((1 : H) ⊗ₜ[k] x) = X.ρ (coord k H a D d z) x ⊗ₜ[k] d.symm 1 := by
    let f := (regularHomEquiv k H (I.obj D).1).symm z
    have eq : f.hom.hom (1 : H) = z := (regularHomEquiv k H _).apply_symm_apply z
    change ((CentralEnd.inductionHomEquiv k a _ D f).app X).hom.hom _ = _
    rw [inductionHomEquiv_app]
    change (((I.obj D).2.β X).hom ≫ X ◁ a.counit.app D).hom.hom (f.hom.hom (1 : H) ⊗ₜ[k] x) = _
    rw [eq, evaluate k H a D d]
  constructor
  · intro z w e
    apply E.injective
    refine NatTrans.ext (funext fun X => free_ext k H X (X ⊗ D) fun x => ?_)
    exact (test z X x).trans (by rw [e]; exact (test w X x).symm)
  · intro h
    obtain ⟨z,eq⟩ := E.surjective (family k H D d h)
    refine ⟨z,?_⟩
    have u := test z (regular k H) (1 : H)
    rw [eq] at u
    change (extend k H _ _ _).hom.hom _ = _ at u
    rw [extend_apply] at u
    change (h * 1) ⊗ₜ[k] d.symm 1 = (coord k H a D d z * 1) ⊗ₜ[k] d.symm 1 at u
    simpa using congrArg (fun t => TensorProduct.rid k H (d.toLinearMap.lTensor H t)) u.symm

end CatLib.HopfIndicator
