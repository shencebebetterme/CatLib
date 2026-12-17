/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:54:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Coalgebra

/-! # Coinvariants as a K-module algebra and coalgebra (EGNO 8.25.3) -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "p" => projection i π
local notation "q" => LinearMap.rangeRestrict (projection i π)

/-- The coinvariant algebra with carrier definitionally equal to the range of p. -/
abbrev rangeAlgebra : Subalgebra k A :=
  { (coinvariants π).copy ((p).range : Set A)
      (congrArg (fun N : Submodule k A => (N : Set A)) (coinvariants_toSubmodule i π split).symm) with
    carrier := (p).range }

local notation "B" => rangeAlgebra i π split

/-- Corestriction of the projection to the coinvariant subalgebra. -/
def project : A →ₗ[k] B := q

/-- The Radford action with the coinvariant subalgebra as carrier. -/
def moduleAction : K →ₐ[k] Module.End k B := action i π split

@[simp] theorem project_coinvariant (b : B) : project i π split b.val = b :=
  Subtype.ext (projection_of_coinvariant i π ((mem_range_iff_coaction i π split b).mp b.property))

/-- The Radford projection is left-linear over the coinvariant algebra. -/
theorem projection_coinvariant_mul (b : B) (a : A) :
    project i π split (b.val * a) = b * project i π split a := by
  obtain ⟨t,rfl⟩ := multiply_surjective i π a
  induction t with
  | tmul c h =>
    let c' : B := c
    change project i π split (b.val * (c'.val * i h)) = b * project i π split (c'.val * i h)
    have proj (x : B) : project i π split (x.val * i h) = counit (R := k) h • x := by
      apply Subtype.ext
      change (p) (x.val * i h) = _
      rw [projection_mul_inclusion i π split]
      exact congrArg (counit (R := k) h • ·) (congrArg Subtype.val (project_coinvariant i π split x))
    rw [← mul_assoc, show b.val * c'.val = (b * c').val by rfl, proj, proj c']
    exact (Algebra.mul_smul_comm _ _ _).symm
  | add x y hx hy =>
    simp only [map_add, mul_add, hx, hy]

/-- Normalized K-action on the unit of the coinvariant algebra. -/
theorem action_one (h : K) : action i π split h (1 : B) = counit (R := k) h • (1 : B) := by
  apply Subtype.ext
  change (p) (i h * 1) = counit (R := k) h • (1 : A)
  rw [mul_one, ← one_mul (i h), projection_mul_inclusion i π split]
  exact congrArg (counit (R := k) h • ·) (congrArg Subtype.val (project_coinvariant i π split (1 : B)))

/-- The multiplication on B is K-linear for the coproduct action. -/
theorem action_product (h : K) {ι : Type*} (r : Repr k h ι) (b c : B) :
    moduleAction i π split h (b * c) =
      ∑ j ∈ r.index, moduleAction i π split (r.left j) b * moduleAction i π split (r.right j) c := by
  change project i π split (i h * (b.val * c.val)) = _
  rw [← mul_assoc, cross_relation i π split h r b, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  exact projection_coinvariant_mul i π split _ _

/-- The counit of the coinvariants is K-linear to the trivial module. -/
theorem counit_action (h : K) (b : B) :
    counit (R := k) (action i π split h b).val = counit h * counit b.val := by
  rw [action_apply, counit_projection i π split, Bialgebra.counit_mul, CoalgHomClass.counit_comp_apply]

/-- The coproduct of B is K-linear for the ordinary tensor product action. -/
theorem projectedComul_action (h : K) {ι : Type*} (s : Repr k h ι) (b : B) :
    projectedComul i π (action i π split h b).val = ∑ j ∈ s.index,
      TensorProduct.map (action i π split (s.left j)) (action i π split (s.right j))
        (projectedComul i π b.val) := by
  rw [action_apply, projectedComul_projection i π split]
  let r := ℛ k b.val
  have proj (l : K) (x : A) : (q) (i l * x) = action i π split l ((q) x) :=
    Subtype.ext (projection_mul_projection i π split (i l) x).symm
  unfold projectedComul
  simp only [LinearMap.comp_apply]
  rw [← ((s.induced i).mul r).eq, ← r.eq, map_sum, map_sum]
  simp only [Repr.mul_index, Repr.induced_index, Repr.mul_left, Repr.induced_left, Repr.mul_right,
    Repr.induced_right, Function.comp_apply, Finset.sum_product, map_sum, TensorProduct.map_tmul, proj]

end CatLib.RadfordBiproduct

