/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:43:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.ToQuasiHopf

/-! # Corresponding data on the two sides of a change of coefficients -/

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

abbrev Comparison.square (m : Comparison R k ι A H) := m.tensor m
abbrev Comparison.cube (m : Comparison R k ι A H) := m.tensor m.square
abbrev Comparison.fourth (m : Comparison R k ι A H) := m.tensor m.cube

structure Link (m : Comparison R k ι A H) (d : Data R A) (D : Data k H) : Prop where
  delta : ∀ x, m.square.incl (d.delta x) = D.delta (m.incl x)
  counit : ∀ x, algebraMap R k (d.counit x) = D.counit (m.incl x)
  phi : m.cube.incl d.phi = D.phi
  invPhi : m.cube.incl d.invPhi = D.invPhi
  antipode : ∀ x, m.incl (d.antipode x) = D.antipode (m.incl x)
  inverse : ∀ x, m.incl (d.inverse x) = D.inverse (m.incl x)
  alpha : m.incl d.alpha = D.alpha
  beta : m.incl d.beta = D.beta
  integral : m.incl d.integral = D.integral

def Data.extend (m : Comparison R k ι A H) (d : Data R A) : Data k H where
  delta := m.extend m.square d.delta
  counit := m.extend (Comparison.scalar R k) d.counit
  phi := m.cube.incl d.phi
  invPhi := m.cube.incl d.invPhi
  antipode := m.extend m d.antipode
  inverse := m.extend m d.inverse
  alpha := m.incl d.alpha
  beta := m.incl d.beta
  integral := m.incl d.integral

theorem Data.link (m : Comparison R k ι A H) (d : Data R A) : Link m d (d.extend m) :=
  ⟨m.extend_matches m.square d.delta,m.extend_matches (Comparison.scalar R k) d.counit,
    rfl,rfl,m.extend_matches m d.antipode,m.extend_matches m d.inverse,rfl,rfl,rfl⟩

theorem Comparison.counit_smul {x : A} {z : H} (m : Comparison R k ι A H)
    (h : m.incl x = z) (c : R) : m.incl (c • x) = algebraMap R k c • z := by
  rw [map_smul,h,algebraMap_smul]

end CatLib.ScalarDescent.Quasi
