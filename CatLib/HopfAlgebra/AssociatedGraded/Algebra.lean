/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:53:09 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.TensorMap
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-! # The associated graded ring of a filtered algebra

The underlying vector space is unchanged in the split model. Multiplication
takes the top component of each product of homogeneous vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.SplitGrading
open TensorProduct DirectSum
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (d : SplitGrading k V)

/-- Type synonym for the associated graded vector space in a chosen splitting. -/
def Graded (_d : SplitGrading k V) := V

instance : AddCommGroup d.Graded := inferInstanceAs (AddCommGroup V)
instance : Module k d.Graded := inferInstanceAs (Module k V)

/-- The degree-n submodule in the graded type. -/
def summand : ℕ → Submodule k d.Graded := d.part

variable {A : Type*} [Ring A] [Algebra k A]
variable (p : SplitGrading k A)

/-- The split filtration is multiplicative and contains the unit in stage zero. -/
class IsFilteredAlgebra : Prop where
  one : (1 : A) ∈ p.stage 0
  mul : ∀ i j, ∀ x ∈ p.stage i, ∀ y ∈ p.stage j, x * y ∈ p.stage (i + j)

variable [p.IsFilteredAlgebra]

theorem one_mem : (1 : A) ∈ p.part 0 := p.stage_zero ▸ IsFilteredAlgebra.one (p := p)

theorem mul_filtered : (p.tensor p).Filtered p (LinearMap.mul' k A) := by
  apply filtered_of_part
  intro n
  refine p.tensorPart_map_le p n _ _ ?_
  rintro i j rfl x hx y hy
  exact IsFilteredAlgebra.mul (p := p) i j x (p.le_stage le_rfl hx) y (p.le_stage le_rfl hy)

/-- The associated graded multiplication, as a linear map on the original tensor square. -/
def product : A ⊗[k] A →ₗ[k] A := (p.tensor p).gr p (LinearMap.mul' k A)

theorem product_assoc :
    p.product ∘ₗ p.product.rTensor A =
      p.product ∘ₗ p.product.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap := by
  let m := LinearMap.mul' k A
  let α := (TensorProduct.assoc k A A A).toLinearMap
  have h : m ∘ₗ m.rTensor A = m ∘ₗ m.lTensor A ∘ₗ α := by
    refine TensorProduct.ext' fun t z => ?_
    induction t using TensorProduct.inductionOn with
    | add _ _ a b => simp only [add_tmul, map_add, a, b]
    | tmul x y => exact mul_assoc x y z
  have hr : ((p.tensor p).tensor p).Filtered (p.tensor p) (m.rTensor A) :=
    tensor_filtered _ _ _ _ p.mul_filtered p.filtered_id
  have hl : (p.tensor (p.tensor p)).Filtered (p.tensor p) (m.lTensor A) :=
    tensor_filtered _ _ _ _ p.filtered_id p.mul_filtered
  have ha := p.homogeneous_assoc p p
  have hh := congrArg (((p.tensor p).tensor p).gr p) h
  rw [gr_comp _ _ _ hr p.mul_filtered, gr_comp _ _ _ (hl.comp (filtered_of_homogeneous _ _ ha))
    p.mul_filtered, gr_comp _ _ _ (filtered_of_homogeneous _ _ ha) hl,
    gr_rTensor _ _ _ p.mul_filtered, gr_lTensor _ _ _ p.mul_filtered,
    gr_eq_of_homogeneous _ _ ha] at hh
  exact hh

theorem product_one (x : A) : p.product (x ⊗ₜ[k] 1) = x := by
  induction x using Decomposition.inductionOn p.part with
  | zero => simp
  | add _ _ a b => simp [add_tmul, a, b]
  | homogeneous x =>
    rw [product, gr_of_mem _ _ _ (p.tmul_mem_tensorPart p x.property p.one_mem),
      LinearMap.mul'_apply, mul_one]
    exact p.proj_same x.property

theorem one_product (x : A) : p.product (1 ⊗ₜ[k] x) = x := by
  induction x using Decomposition.inductionOn p.part with
  | zero => simp
  | add _ _ a b => simp [tmul_add, a, b]
  | homogeneous x =>
    rw [product, gr_of_mem _ _ _ (p.tmul_mem_tensorPart p p.one_mem x.property),
      LinearMap.mul'_apply, one_mul, zero_add]
    exact p.proj_same x.property

instance gradedRing : Ring p.Graded where
  __ := (inferInstance : AddCommGroup p.Graded)
  one := (1 : A)
  mul x y := p.product (x ⊗ₜ[k] y)
  mul_assoc x y z := LinearMap.congr_fun p.product_assoc ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
  one_mul := p.one_product
  mul_one := p.product_one
  zero_mul x := by change p.product ((0 : A) ⊗ₜ[k] x) = 0; simp
  mul_zero x := by change p.product (x ⊗ₜ[k] (0 : A)) = 0; simp
  left_distrib x y z := by
    change p.product (x ⊗ₜ[k] (y + z)) = p.product (x ⊗ₜ[k] y) + p.product (x ⊗ₜ[k] z)
    rw [tmul_add, map_add]
  right_distrib x y z := by
    change p.product ((x+y) ⊗ₜ[k] z) = p.product (x ⊗ₜ[k] z) + p.product (y ⊗ₜ[k] z)
    rw [add_tmul, map_add]

instance gradedAlgebra : Algebra k p.Graded :=
  Algebra.ofModule (fun r x y => by
    change p.product ((r • x) ⊗ₜ[k] y) = r • p.product (x ⊗ₜ[k] y)
    rw [← smul_tmul', map_smul]) (fun r x y => by
    change p.product (x ⊗ₜ[k] (r • y)) = r • p.product (x ⊗ₜ[k] y)
    rw [tmul_smul, map_smul])

instance : GradedAlgebra p.summand where
  toDecomposition := inferInstanceAs (Decomposition p.part)
  one_mem := p.one_mem
  mul_mem := fun {_ _ _ _} hx hy =>
    gr_homogeneous _ _ (LinearMap.mul' k A) _ _ (p.tmul_mem_tensorPart p hx hy)

theorem mul'_eq : LinearMap.mul' k p.Graded = (show p.Graded ⊗[k] p.Graded →ₗ[k] p.Graded from
    p.product) :=
  TensorProduct.ext' fun _ _ => rfl

end CatLib.SplitGrading
