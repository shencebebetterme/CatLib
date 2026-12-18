/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:23:01 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Words
public import Mathlib.LinearAlgebra.Trace

/-! # Indicators of pivotal objects with arbitrary integer winding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

section LinearAlgebra
variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

private def transportAut (e : A ≃ₗ[k] B) : (A ≃ₗ[k] A) →* (B ≃ₗ[k] B) where
  toFun u := (e.symm.trans u).trans e
  map_one' := by ext x; exact e.apply_symm_apply x
  map_mul' u v := by
    ext x
    change e (u (v (e.symm x))) = e (u (e.symm (e (v (e.symm x)))))
    rw [e.symm_apply_apply]

theorem trace_winding (e : A ≃ₗ[k] B) (u : A ≃ₗ[k] A) (v : B ≃ₗ[k] B)
    (h : ∀ x, v (e x) = e (u x)) (r : ℤ) :
    LinearMap.trace k _ (u ^ r).toLinearMap = LinearMap.trace k _ (v ^ r).toLinearMap := by
  have hv : v = transportAut e u := by
    ext x
    change v x = e (u (e.symm x))
    rw [← h, e.apply_symm_apply]
  rw [hv, ← map_zpow]
  exact (LinearMap.trace_conj' (u ^ r).toLinearMap e).symm

end LinearAlgebra

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Definition 5.1 in degree n+1. There is no periodicity hypothesis on the
chosen double-dual component, so negative powers use the actual inverse. -/
def positive (V : PivotalPair C) (n : ℕ) (r : ℤ) : k :=
  LinearMap.trace k _ (step k V n ^ r).toLinearMap

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

def wordEquiv (X : C) (n : ℕ) :
    (𝟙_ C ⟶ tensorPowerObject X n) ≃ₗ[k] (𝟙_ D ⟶ tensorPowerObject (F.obj X) n) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k)
    ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _)).trans
    (Linear.homCongr k (εIso F).symm (wordIso F X n).symm)

omit [RightRigidCategory C] [RightRigidCategory D] [MonoidalPreadditive C]
    [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D] in
theorem wordEquiv_apply (X : C) (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject X n) :
    wordEquiv k F X n f = wordMap F X n f := assoc _ _ _

/-- Positive-degree case of Shimizu's Theorem 5.3. -/
theorem positive_map (V : PivotalPair C) (n : ℕ) (r : ℤ) :
    positive k V n r = positive k (image F V) n r := by
  apply trace_winding (wordEquiv k F V.obj (n+1)) (step k V n) (step k (image F V) n)
  intro f
  rw [wordEquiv_apply,wordEquiv_apply]
  exact step_map F k V n f


end CatLib.FusionCenter.PivotalPair
