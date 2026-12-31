/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:44:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.PentagonMaps

/-! # Compatibility of the quasi-antipode contractions -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {R k ι : Type*} [CommRing R] [Field k] [Algebra R k]
    {A H : Type*} [Ring A] [Algebra R A]
    [Ring H] [Algebra k H] [Algebra R H] [IsScalarTower R k H]

variable {m : Comparison R k ι A H} {d : Data R A} {D : Data k H}

theorem Comparison.contract {f g : A →ₗ[R] A} {F G : H →ₗ[k] H}
    (a : m.Matches m f F) (b : m.Matches m g G) :
    m.square.Matches m (Quasi.contract f g) (Quasi.contract F G) := by
  intro t
  rw [Quasi.contract,Quasi.contract,LinearMap.comp_apply,LinearMap.comp_apply,
    m.toBasisModel.multiplication m.mul,
    BasisModel.tensor_map _ _ _ _ f F a g G b]
  rfl

theorem Comparison.triple {f g h : A →ₗ[R] A} {F G J : H →ₗ[k] H}
    (a : m.Matches m f F) (b : m.Matches m g G) (c : m.Matches m h J) :
    m.cube.Matches m (Quasi.triple f g h) (Quasi.triple F G J) := by
  intro t
  rw [Quasi.triple,Quasi.triple,LinearMap.comp_apply,LinearMap.comp_apply,
    m.toBasisModel.multiplication m.mul,
    BasisModel.tensor_map _ _ _ _ f F a (Quasi.contract g h) (Quasi.contract G J)
      (Comparison.contract b c)]
  rfl

namespace Link

variable (l : Link m d D)
include l

theorem eval : m.square.Matches m
    (contract d.antipode (LinearMap.mulLeft R d.alpha))
    (contract D.antipode (LinearMap.mulLeft k D.alpha)) := by
  apply Comparison.contract l.antipode
  intro x
  change m.incl (d.alpha*x) = D.alpha * m.incl x
  rw [m.mul,l.alpha]

theorem coeval : m.square.Matches m
    (contract (LinearMap.mulRight R d.beta) d.antipode)
    (contract (LinearMap.mulRight k D.beta) D.antipode) := by
  refine Comparison.contract ?_ l.antipode
  intro x
  change m.incl (x*d.beta) = m.incl x * D.beta
  rw [m.mul,l.beta]

theorem triangle : m.cube.Matches m
    (triple (LinearMap.mulRight R d.beta) d.antipode (LinearMap.mulLeft R d.alpha))
    (triple (LinearMap.mulRight k D.beta) D.antipode (LinearMap.mulLeft k D.alpha)) := by
  refine Comparison.triple ?_ l.antipode ?_
  · intro x
    change m.incl (x*d.beta) = m.incl x * D.beta
    rw [m.mul,l.beta]
  intro x
  change m.incl (d.alpha*x) = D.alpha * m.incl x
  rw [m.mul,l.alpha]

theorem triangle_inv : m.cube.Matches m
    (triple ((LinearMap.mulRight R d.alpha).comp d.antipode)
      (LinearMap.mulRight R d.beta) d.antipode)
    (triple ((LinearMap.mulRight k D.alpha).comp D.antipode)
      (LinearMap.mulRight k D.beta) D.antipode) := by
  refine Comparison.triple ?_ ?_ l.antipode
  · intro x
    change m.incl (d.antipode x * d.alpha) = D.antipode (m.incl x) * D.alpha
    rw [m.mul,l.antipode,l.alpha]
  intro x
  change m.incl (x*d.beta) = m.incl x * D.beta
  rw [m.mul,l.beta]

end Link

end CatLib.ScalarDescent.Quasi
