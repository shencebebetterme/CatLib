/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:45:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.ExtendMaps

/-! # Specializing the quasi-Hopf identities along an arbitrary scalar map -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {R k ι : Type*} [CommRing R] [Field k] [Algebra R k]
    {A H : Type*} [Ring A] [Algebra R A]
    [Ring H] [Algebra k H] [Algebra R H] [IsScalarTower R k H]

variable {m : Comparison R k ι A H} {d : Data R A} {D : Data k H}

theorem Link.specialize (l : Link m d D) (v : d.Laws) : D.Laws := by
  constructor
  · simpa only [l.delta,m.one,m.square.one] using congrArg m.square.incl v.delta_one
  · exact Comparison.extend_mul (m := m) (p := m.square) l.delta v.delta_mul
  · simpa only [l.counit,m.one,map_one] using congrArg (algebraMap R k) v.counit_one
  · exact Comparison.extend_mul (m := m) (p := Comparison.scalar R k) l.counit v.counit_mul
  · simpa only [m.cube.mul,l.phi,l.invPhi,m.cube.one] using congrArg m.cube.incl v.phi_inv
  · simpa only [m.cube.mul,l.phi,l.invPhi,m.cube.one] using congrArg m.cube.incl v.inv_phi
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy
      rw [map_add,map_add,hx,hy,map_add,mul_add,add_mul]
    · intro c x hx
      rw [map_smul,map_smul,hx,map_smul,mul_smul_comm,smul_mul_assoc]
    intro x
    have h := congrArg m.cube.incl (v.quasi_coassoc x)
    rwa [l.left,l.delta,m.cube.mul,m.cube.mul,l.phi,l.invPhi,l.onLeft,l.delta] at h
  · have h := congrArg m.fourth.incl v.pentagon
    rwa [m.fourth.mul,l.third,l.first,m.fourth.mul,m.fourth.mul,
      m.tmul m.cube,l.middle,m.append,l.phi,m.one] at h
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,hx,hy]
    · intro c x hx; rw [map_smul,map_smul,hx]
    intro x
    rw [← l.delta,← l.counitLeft,v.counit_left]
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,hx,hy]
    · intro c x hx; rw [map_smul,map_smul,hx]
    intro x
    rw [← l.delta,← l.counitRight,v.counit_right]
  · rw [← l.phi,← l.normalize,v.normalized,m.square.one]
  · simpa only [m.one,l.antipode] using congrArg m.incl v.antipode_one
  · exact Comparison.extend_anti (m := m) l.antipode v.antipode_mul
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,hx,hy]
    · intro c x hx; rw [map_smul,map_smul,hx]
    intro x
    rw [← l.antipode,← l.inverse,v.inverse_left]
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,hx,hy]
    · intro c x hx; rw [map_smul,map_smul,hx]
    intro x
    rw [← l.inverse,← l.antipode,v.inverse_right]
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,hx,hy,map_add,add_smul]
    · intro c x hx; rw [map_smul,map_smul,hx,map_smul,smul_eq_mul,mul_smul]
    intro x
    rw [← l.delta,← l.eval,v.eval_identity,m.counit_smul l.alpha,l.counit]
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [map_add,map_add,hx,hy,map_add,add_smul]
    · intro c x hx; rw [map_smul,map_smul,hx,map_smul,smul_eq_mul,mul_smul]
    intro x
    rw [← l.delta,← l.coeval,v.coeval_identity,m.counit_smul l.beta,l.counit]
  · rw [← l.phi,← l.triangle,v.triangle,m.one]
  · rw [← l.invPhi,← l.triangle_inv,v.triangle_inv,m.one]
  · refine m.spanning (by simp) ?_ ?_ ?_
    · intro x y hx hy; rw [add_mul,hx,hy,map_add,add_smul]
    · intro c x hx; rw [smul_mul_assoc,hx,map_smul,smul_eq_mul,mul_smul]
    intro x
    have h := congrArg m.incl (v.invariant x)
    rwa [m.mul,l.integral,m.counit_smul l.integral,l.counit] at h
  rw [← l.integral,← l.counit,v.normalized_integral,map_one]

end CatLib.ScalarDescent.Quasi
