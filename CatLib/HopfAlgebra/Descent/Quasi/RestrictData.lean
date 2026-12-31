/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:47:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.Subalgebra

/-! # Restricting all structure maps to the coefficient ring -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.Quasi
open Module Function
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {R k ι H : Type*} [CommRing R] [Field k] [Algebra R k]
    [Ring H] [Algebra k H] [Algebra R H] [IsScalarTower R k H]
    {b : Basis ι k H} {D : Data k H}

/-- All the indicated elements and maps have coefficients in the smaller ring. -/
structure Fits (R : Type*) [CommRing R] [Algebra R k] [Algebra R H] [IsScalarTower R k H]
    (b : Basis ι k H) (D : Data k H) : Prop where
  delta : ∀ i, D.delta (b i) ∈ Submodule.span R (Set.range (b.tensorProduct b))
  counit : ∀ i, D.counit (b i) ∈ Set.range (algebraMap R k)
  phi : D.phi ∈ Submodule.span R (Set.range (b.tensorProduct (b.tensorProduct b)))
  invPhi : D.invPhi ∈ Submodule.span R (Set.range (b.tensorProduct (b.tensorProduct b)))
  antipode : ∀ i, D.antipode (b i) ∈ Submodule.span R (Set.range b)
  inverse : ∀ i, D.inverse (b i) ∈ Submodule.span R (Set.range b)
  alpha : D.alpha ∈ Submodule.span R (Set.range b)
  beta : D.beta ∈ Submodule.span R (Set.range b)
  integral : D.integral ∈ Submodule.span R (Set.range b)

variable [IsDomain R] [IsTorsionFree R k]

theorem Fits.restrict (t : Fits R b D) (c : Closed R b) :
    ∃ d : Data R c.algebra, Link c.compare d D := by
  let m := c.compare
  let B := m.toBasisModel
  let C := m.square.toBasisModel
  let S := BasisModel.scalar R k
  have v (i) : D.delta (B.target i) ∈ LinearMap.range C.incl := by
    rw [C.range_eq]; exact t.delta i
  have u (i) : D.counit (B.target i) ∈ LinearMap.range S.incl := t.counit i
  have a (i) : D.antipode (B.target i) ∈ LinearMap.range B.incl := by
    rw [B.range_eq]; exact t.antipode i
  have w (i) : D.inverse (B.target i) ∈ LinearMap.range B.incl := by
    rw [B.range_eq]; exact t.inverse i
  obtain ⟨J,j⟩ : D.phi ∈ LinearMap.range m.cube.incl := by
    rw [m.cube.toBasisModel.range_eq]; exact t.phi
  obtain ⟨I,i⟩ : D.invPhi ∈ LinearMap.range m.cube.incl := by
    rw [m.cube.toBasisModel.range_eq]; exact t.invPhi
  exact ⟨⟨B.descend C D.delta v,B.descend S D.counit u,J,I,
    B.descend B D.antipode a,B.descend B D.inverse w,⟨_,t.alpha⟩,⟨_,t.beta⟩,⟨_,t.integral⟩⟩,
    B.incl_descend C _ v,B.incl_descend S _ u,j,i,B.incl_descend B _ a,B.incl_descend B _ w,
    rfl,rfl,rfl⟩

theorem Fits.laws (t : Fits R b D) (c : Closed R b) (h : D.Laws) :
    ∃ d : Data R c.algebra, d.Laws := by
  obtain ⟨d,e⟩ := t.restrict c
  exact ⟨d,e.reflect h⟩

end CatLib.ScalarDescent.Quasi
