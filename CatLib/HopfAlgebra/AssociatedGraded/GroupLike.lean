/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:04:07 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.Pointed
public import CatLib.HopfAlgebra.AssociatedGraded.PointedGraded

/-! # Grouplikes of an associated graded coalgebra

Every grouplike lies in filtration degree zero, both before and after
passage to the associated graded. On that degree the coproduct, counit
and (for a Hopf filtration) product are unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open Coalgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  (p : SplitGrading k C) [p.IsFilteredCoalgebra]

theorem groupLike_mem_zero (g : GroupLike k C) : g.val ∈ p.part 0 :=
  p.coradical_le (groupLike_mem_coradical_zero g)

theorem graded_groupLike_mem_zero (g : GroupLike k p.Graded) : g.val ∈ p.summand 0 :=
  p.graded_coradical_le (groupLike_mem_coradical_zero g)

/-- The two sets of grouplikes are identified by the identity on vectors. -/
def groupLikeEquiv : GroupLike k C ≃ GroupLike k p.Graded where
  toFun g :=
    ⟨g.val, (p.augmentation_of_zero (p.groupLike_mem_zero g)).trans g.2.counit_eq_one,
      (p.coproduct_of_zero (p.groupLike_mem_zero g)).trans g.2.comul_eq_tmul_self⟩
  invFun g :=
    ⟨g.val, (p.augmentation_of_zero (p.graded_groupLike_mem_zero g)).symm.trans g.2.counit_eq_one,
      (p.coproduct_of_zero (p.graded_groupLike_mem_zero g)).symm.trans g.2.comul_eq_tmul_self⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If the original degree zero is the coradical of a pointed coalgebra,
it is also the coradical after passage to the associated graded. -/
theorem graded_coradical_zero (pt : IsPointedCoalgebra k C)
    (h : p.part 0 = coalgebraCoradicalFiltration k C 0) :
    p.summand 0 = coalgebraCoradicalFiltration k p.Graded 0 := by
  refine le_antisymm ?_ p.graded_coradical_le
  change p.part 0 ≤ (show Submodule k C from coalgebraCoradicalFiltration k p.Graded 0)
  rw [h, pt.coradical_zero_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  exact groupLike_mem_coradical_zero (p.groupLikeEquiv g)

section
variable {A : Type*} [Ring A] [Bialgebra k A] (d : SplitGrading k A)
  [d.IsFilteredAlgebra] [d.IsFilteredCoalgebra]

omit [d.IsFilteredCoalgebra] in
theorem product_of_zero {x y : A} (hx : x ∈ d.part 0) (hy : y ∈ d.part 0) :
    d.product (x ⊗ₜ[k] y) = x * y := by
  have hm := d.mul_mem_stage (d.le_stage le_rfl hx) (d.le_stage le_rfl hy)
  rw [zero_add, stage_zero] at hm
  rw [product, gr_of_mem _ _ _ (d.tmul_mem_tensorPart d hx hy), LinearMap.mul'_apply,
    d.proj_same hm]

/-- The grouplikes agree as groups, including their full multiplication. -/
def groupLikeMulEquiv : GroupLike k A ≃* GroupLike k d.Graded where
  toEquiv := d.groupLikeEquiv
  map_mul' g h := GroupLike.ext
    (d.product_of_zero (d.groupLike_mem_zero g) (d.groupLike_mem_zero h)).symm

@[simp] theorem groupLikeMulEquiv_val (g : GroupLike k A) :
    (d.groupLikeMulEquiv g).val = (show d.Graded from g.val) := rfl

end
end CatLib.SplitGrading
