/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:46:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Quasi.ExtendLaws

/-! # The algebra spanned by the basis over a smaller ring -/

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

structure Closed (R : Type*) [CommRing R] [Algebra R H] (b : Basis ι k H) : Prop where
  one : (1 : H) ∈ Submodule.span R (Set.range b)
  mul : ∀ i j, b i * b j ∈ Submodule.span R (Set.range b)

namespace Closed

variable (h : Closed R b)
local notation "W" => Submodule.span R (Set.range b)

omit [Algebra R k] [IsScalarTower R k H] in
include h in
theorem mul_mem {x y : H} (a : x ∈ W) (c : y ∈ W) : x*y ∈ W := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ W) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a c
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact h.mul i j
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ i j; rw [add_mul]; exact (W).add_mem i j
  · intro x y z _ _ _ i j; rw [mul_add]; exact (W).add_mem i j
  · intro t x y _ _ i; rw [smul_mul_assoc]; exact (W).smul_mem t i
  · intro t x y _ _ i; rw [mul_smul_comm]; exact (W).smul_mem t i

def algebra : Subalgebra R H where
  carrier := W
  zero_mem' := (W).zero_mem
  one_mem' := h.one
  add_mem' := (W).add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' t := by rw [Algebra.algebraMap_eq_smul_one]; exact (W).smul_mem t h.one

variable [IsDomain R] [IsTorsionFree R k]

def compare : Comparison R k ι h.algebra H where
  source := b.restrictScalars R
  target := b
  incl := h.algebra.val.toLinearMap
  basis_eq := b.restrictScalars_apply R
  one := rfl
  mul _ _ := rfl

end Closed

end CatLib.ScalarDescent.Quasi
