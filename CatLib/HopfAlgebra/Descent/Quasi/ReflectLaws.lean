/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:44:35 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.EvaluationMaps

/-! # Reflecting all quasi-Hopf identities in the coefficient ring -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 930000

variable {R k ι : Type*} [CommRing R] [Field k] [Algebra R k]
    {A H : Type*} [Ring A] [Algebra R A]
    [Ring H] [Algebra k H] [Algebra R H] [IsScalarTower R k H]

variable {m : Comparison R k ι A H} {d : Data R A} {D : Data k H}

theorem Link.reflect [IsDomain R] [IsTorsionFree R k] (l : Link m d D)
    (v : D.Laws) : d.Laws := by
  have i := m.toBasisModel.injective
  have j := m.square.toBasisModel.injective
  have a := m.cube.toBasisModel.injective
  have b := m.fourth.toBasisModel.injective
  have e := FaithfulSMul.algebraMap_injective R k
  constructor
  · apply j
    rw [l.delta,m.one,v.delta_one,m.square.one]
  · intro x y
    apply j
    rw [l.delta,m.mul,v.delta_mul,m.square.mul,l.delta,l.delta]
  · apply e
    rw [l.counit,m.one,v.counit_one,map_one]
  · intro x y
    apply e
    rw [l.counit,m.mul,v.counit_mul,map_mul,l.counit,l.counit]
  · apply a
    rw [m.cube.mul,l.phi,l.invPhi,v.phi_inv,m.cube.one]
  · apply a
    rw [m.cube.mul,l.invPhi,l.phi,v.inv_phi,m.cube.one]
  · intro x
    apply a
    rw [l.left,l.delta,v.quasi_coassoc,m.cube.mul,m.cube.mul,l.phi,l.invPhi,l.onLeft,l.delta]
  · apply b
    rw [m.fourth.mul,l.third,l.first,l.phi,v.pentagon,m.fourth.mul,m.fourth.mul,
      m.tmul m.cube,l.middle,m.append,l.phi,m.one]
  · intro x
    apply i
    rw [l.counitLeft,l.delta,v.counit_left]
  · intro x
    apply i
    rw [l.counitRight,l.delta,v.counit_right]
  · apply j
    rw [l.normalize,l.phi,v.normalized,m.square.one]
  · apply i
    rw [l.antipode,m.one,v.antipode_one]
  · intro x y
    apply i
    rw [l.antipode,m.mul,v.antipode_mul,m.mul,l.antipode,l.antipode]
  · intro x
    apply i
    rw [l.inverse,l.antipode,v.inverse_left]
  · intro x
    apply i
    rw [l.antipode,l.inverse,v.inverse_right]
  · intro x
    apply i
    rw [l.eval,l.delta,v.eval_identity,m.counit_smul l.alpha,l.counit]
  · intro x
    apply i
    rw [l.coeval,l.delta,v.coeval_identity,m.counit_smul l.beta,l.counit]
  · apply i
    rw [l.triangle,l.phi,v.triangle,m.one]
  · apply i
    rw [l.triangle_inv,l.invPhi,v.triangle_inv,m.one]
  · intro x
    apply i
    rw [m.mul,l.integral,v.invariant,m.counit_smul l.integral,l.counit]
  apply e
  rw [l.counit,l.integral,v.normalized_integral,map_one]

end CatLib.ScalarDescent.Quasi
