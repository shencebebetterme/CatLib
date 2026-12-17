/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:56:30 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearTransformations
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery
public import CatLib.HopfAlgebra.FiniteModuleRep.BidualTrace
public import CatLib.FusionCategory.Dimension.GlobalDimension
public import CatLib.HopfAlgebra.QuasiRep.Hopf
public import CatLib.HopfAlgebra.QuasiRep.Maschke

/-! # The matrix blocks of a split semisimple Hopf algebra

The forgetful functor recovers the algebra. Evaluation on the simple
modules then identifies it with the product of their endomorphism spaces.
The squared norm of a simple module is the trace of conjugation on its block.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Module
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
local notation "F" => forget k H
local notation "I" => SimpleClass (FiniteModuleRep k H)

omit [IsAlgClosed k] in
theorem semisimpleModules (X : C) : IsFiniteSemisimple X :=
  (QuasiBialgebra.ofBialgebra_isQuasiHopf k H).semisimple_iff_rep.mp inferInstance X

/-- The Wedderburn coordinates given by the action on each simple module. -/
def simpleBlocks : H ≃ₗ[k] (∀ i : I, Module.End k i.rep.V) :=
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed C k) (semisimpleModules k H) (F) (F)
  (endAlgEquivOfLarge k H).toLinearEquiv.trans <| (End.linearEquiv (X := F) (R := k)).trans <|
    e.trans (LinearEquiv.piCongrRight fun _ => ModuleCat.homLinearEquiv)

theorem simpleBlocks_apply (a : H) (i : I) (x : i.rep.V) :
    simpleBlocks k H a i x = i.rep.ρ a x :=
  endAlgEquivOfLarge_apply k H a i.rep x

local instance : RigidCategory C := rigidCategory (finite_antipode_bijective k H)
@[instance_reducible] def semisimpleFusion : FusionCategory k C := by
  let := finiteTensorCategory (finite_antipode_bijective k H)
  let : Finite I := FiniteAbelianCategory.finite_simples (k := k)
  exact FusionCategory.ofSemisimple k C (semisimpleModules k H) (ringCategory k H).unit_scalars

attribute [local instance] semisimpleFusion

omit [IsAlgClosed k] in
private theorem scalar_unit (c : End (𝟙_ C)) :
    (TensorCategory.unitEndEquiv (C) k).symm c = c.asHom.hom.hom (1 : k) := by
  let e := TensorCategory.unitEndEquiv (C) k
  have h := congrArg (fun t : End (𝟙_ C) => t.asHom.hom.hom (1 : k)) (e.apply_symm_apply c)
  change e.symm c * 1 = _ at h
  simpa using h

omit [IsAlgClosed k] in
/-- In an ordinary representation category the two quantum traces are the ordinary
traces of the comparison automorphism and of its inverse. -/
theorem squaredNorm_eq_trace_mul {X : C} (s : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso k s = LinearMap.trace k X.V (bidualAutomorphism s).toLinearMap *
      LinearMap.trace k X.V (bidualAutomorphism s).symm.toLinearMap := by
  rw [squaredNormOfIso, scalar_unit, scalar_unit, trace_bidualMap, trace_bidualMap, bidualMap_mate_inverse]
  change _ * LinearMap.trace k (Dual k X.V) (Dual.transpose _) = _
  rw [LinearMap.trace_transpose']
  rfl

end CatLib.FiniteModuleRep
