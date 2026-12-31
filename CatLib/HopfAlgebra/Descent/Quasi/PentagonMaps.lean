/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:43:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.LinkedData

/-! # Compatibility of the operations in the quasi-bialgebra equations -/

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

theorem Comparison.append (m : Comparison R k ι A H) (t : A ⊗[R] (A ⊗[R] A)) :
    m.fourth.incl (Data.append t) = Data.append (m.cube.incl t) := by
  have u := m.left (m.square.tensor m) m.cube (m.assoc m m)
  have v := m.assoc m.square m (t ⊗ₜ[R] 1)
  change (m.tensor (m.square.tensor m)).incl (TensorProduct.assoc R A _ _ (t ⊗ₜ[R] 1)) =
    TensorProduct.assoc k H _ _ ((m.cube.tensor m).incl (t ⊗ₜ[R] 1)) at v
  rw [Comparison.tmul,m.one] at v
  unfold Data.append
  rw [u,v]

namespace Link

variable (l : Link m d D)
include l

theorem left : m.square.Matches m.cube (d.delta.lTensor A) (D.delta.lTensor H) :=
  m.left m m.square l.delta

theorem onLeft : m.square.Matches m.cube d.onLeft D.onLeft := by
  intro t
  rw [Data.onLeft,Data.onLeft,LinearMap.comp_apply,LinearMap.comp_apply,
    m.assoc m m,m.right m m.square l.delta]

theorem third :
    m.cube.Matches m.fourth ((d.delta.lTensor A).lTensor A) ((D.delta.lTensor H).lTensor H) :=
  m.left m.square m.cube l.left

theorem middle : m.cube.Matches m.fourth (d.onLeft.lTensor A) (D.onLeft.lTensor H) :=
  m.left m.square m.cube l.onLeft

theorem first : m.cube.Matches m.fourth d.onFirst D.onFirst := by
  intro t
  rw [Data.onFirst,Data.onFirst,LinearMap.comp_apply,LinearMap.comp_apply,
    m.assoc m m.square,m.right m.square m.square l.delta]

theorem counitLeft : m.square.Matches m d.counitLeft D.counitLeft := by
  intro t
  have q : m.Matches (Comparison.scalar R k) d.counit D.counit := l.counit
  rw [Data.counitLeft,Data.counitLeft,LinearMap.comp_apply,LinearMap.comp_apply,m.lid,m.right m _ q]

theorem counitRight : m.square.Matches m d.counitRight D.counitRight := by
  intro t
  have q : m.Matches (Comparison.scalar R k) d.counit D.counit := l.counit
  rw [Data.counitRight,Data.counitRight,LinearMap.comp_apply,LinearMap.comp_apply,m.rid,m.left m _ q]

theorem normalize :
    m.cube.Matches m.square (d.counitLeft.lTensor A) (D.counitLeft.lTensor H) :=
  m.left m.square m l.counitLeft

end Link

end CatLib.ScalarDescent.Quasi
