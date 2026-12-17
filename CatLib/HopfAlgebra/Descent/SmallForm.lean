/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:01:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Structure

/-! # A Hopf algebra over its ring of structure constants -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) {K H ι : Type*} [CommRing k] [Field K] [Algebra k K] [Ring H] [HopfAlgebra K H]
    [Algebra k H] [IsScalarTower k K H] (b : Basis ι K H)
local notation "W" => Submodule.span k (Set.range b)

/-- Conditions for the structure maps of a Hopf algebra to be defined on
the span over a subring of its specified basis. -/
structure DefinedOver : Prop where
  unit_mem : (1 : H) ∈ W
  mul_mem (i j : ι) : b i * b j ∈ W
  counit_mem (i : ι) : counit (R := K) (b i) ∈ Set.range (algebraMap k K)
  comul_mem (i : ι) : comul (R := K) (b i) ∈ Submodule.span k (Set.range (b.tensorProduct b))
  antipode_mem (i : ι) : antipode K (b i) ∈ W

namespace DefinedOver
variable {k b} (d : DefinedOver k b)

include d in
theorem mul_mem_span {x y : H} (hx : x ∈ W) (hy : y ∈ W) : x*y ∈ W := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ W) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact d.mul_mem i j
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ h h'; rw [add_mul]; exact (W).add_mem h h'
  · intro x y z _ _ _ h h'; rw [mul_add]; exact (W).add_mem h h'
  · intro c x y _ _ h; rw [smul_mul_assoc]; exact (W).smul_mem c h
  · intro c x y _ _ h; rw [mul_smul_comm]; exact (W).smul_mem c h

/-- The algebra consists of vectors whose basis coordinates belong to the
smaller ring. -/
def algebra : Subalgebra k H where
  carrier := W
  zero_mem' := (W).zero_mem
  add_mem' := (W).add_mem
  one_mem' := d.unit_mem
  mul_mem' := d.mul_mem_span
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact (W).smul_mem c d.unit_mem

variable [IsDomain k] [IsTorsionFree k K]

/-- The comparison with the original algebra is its inclusion. -/
def model : BasisModel k K ι d.algebra H where
  source := b.restrictScalars k
  target := b
  incl := d.algebra.val.toLinearMap
  basis_eq := b.restrictScalars_apply k

theorem comul_lifts (i : ι) : comul (R := K) (d.model.target i) ∈
    LinearMap.range (d.model.tensor d.model).incl := by
  rw [BasisModel.range_eq]
  exact d.comul_mem i

theorem counit_lifts (i : ι) : counit (R := K) (d.model.target i) ∈
    LinearMap.range (BasisModel.scalar k K).incl := d.counit_mem i

theorem antipode_lifts (i : ι) : antipode K (d.model.target i) ∈
    LinearMap.range d.model.incl := by
  rw [BasisModel.range_eq]
  exact d.antipode_mem i

/-- The coproduct, counit and antipode restrict, and tensor comparisons
reflect the required identities. -/
@[instance_reducible] def hopf : HopfAlgebra k d.algebra :=
  d.model.hopfAlgebra rfl (fun _ _ => rfl)
    (d.model.descend _ _ d.comul_lifts)
    (d.model.descend _ _ d.counit_lifts)
    (d.model.descend _ _ d.antipode_lifts)
    (d.model.incl_descend _ _ d.comul_lifts)
    (d.model.incl_descend _ _ d.counit_lifts)
    (d.model.incl_descend _ _ d.antipode_lifts)

attribute [local instance] hopf

theorem counit_eq (x : d.algebra) :
    letI := d.hopf
    algebraMap k K (counit (R := k) x) = counit (R := K) (x : H) :=
  d.model.incl_descend _ _ d.counit_lifts x

theorem comul_eq (x : d.algebra) :
    letI := d.hopf
    (d.model.tensor d.model).incl (comul (R := k) x) = comul (R := K) (x : H) :=
  d.model.incl_descend _ _ d.comul_lifts x

theorem antipode_eq (x : d.algebra) : letI := d.hopf; ((antipode k x : d.algebra) : H) = antipode K (x : H) :=
  d.model.incl_descend _ _ d.antipode_lifts x

end DefinedOver
end CatLib.ScalarDescent
