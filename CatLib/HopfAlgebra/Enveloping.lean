/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:51:27 +08:00
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.Primitive

/-! # The universal enveloping Hopf algebra (EGNO 5.5.1 and 5.5.4)

The universal property extends the primitive coproduct, zero counit and
negative inclusion into the opposite algebra. Every identity can be tested
on Lie generators. Neither a basis nor the PBW theorem is needed here.
-/

@[expose] public section
noncomputable section
namespace UniversalEnvelopingAlgebra

open scoped TensorProduct
open TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]
local notation "U" => UniversalEnvelopingAlgebra k L

/-- The image of the Lie algebra generates its enveloping algebra. -/
theorem adjoin_range_ι : Algebra.adjoin k (Set.range (ι k (L := L))) = ⊤ := by
  let S := Algebra.adjoin k (Set.range (ι k (L := L)))
  apply top_unique
  intro a ha
  clear ha
  have surj : Function.Surjective (mkAlgHom k L) :=
    RingCon.mkₐ_surjective (α := k) (ringCon k L)
  obtain ⟨t, rfl⟩ := surj a
  change mkAlgHom k L t ∈ S
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact S.algebraMap_mem _
  | ι x => exact Algebra.subset_adjoin (Set.mem_range_self x)
  | mul _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
  | add _ _ hx hy => rw [map_add]; exact S.add_mem hx hy

/-- Products of Lie generators, including the empty product, span the algebra. -/
theorem span_word_eq_top :
    Submodule.span k (Set.range (fun xs : List L => (xs.map (ι k)).prod)) = ⊤ := by
  have h := congrArg Subalgebra.toSubmodule (adjoin_range_ι k L)
  rw [Algebra.adjoin_eq_span] at h
  change _ = (⊤ : Submodule k U) at h
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  intro a ha
  change a ∈ Submonoid.closure (Set.range (ι k (L := L))) at ha
  induction ha using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    exact ⟨[x], List.prod_singleton⟩
  | one => exact ⟨[], rfl⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨xs, rfl⟩ := hx
    obtain ⟨ys, rfl⟩ := hy
    exact ⟨xs ++ ys, by simp only [List.map_append, List.prod_append]⟩

variable {L}

/-- The canonical inclusion is injective whenever the Lie algebra admits a
faithful realization inside an associative algebra. -/
theorem ι_injective_of_injective {A : Type*} [Ring A] [Algebra k A]
    (f : L →ₗ⁅k⁆ A) (hf : Function.Injective f) : Function.Injective (ι k (L := L)) := by
  intro x y h
  apply hf
  rw [← lift_ι_apply k f x, ← lift_ι_apply k f y, h]

/-- To compare algebra maps it suffices to compare their values on Lie generators. -/
theorem algHom_ext_ι {A : Type*} [Ring A] [Algebra k A] {f g : U →ₐ[k] A}
    (h : ∀ x : L, f (ι k x) = g (ι k x)) : f = g :=
  hom_ext k (LieHom.ext h)

variable (L)

/-- The primitive formula respects brackets since the two tensor factors commute. -/
def primitiveLieHom : L →ₗ⁅k⁆ U ⊗[k] U where
  toLinearMap := ((TensorProduct.mk k U U 1) + (TensorProduct.mk k U U).flip 1).comp
    (ι k).toLinearMap
  map_lie' {x y} := by
    change 1 ⊗ₜ[k] ι k ⁅x, y⁆ + ι k ⁅x, y⁆ ⊗ₜ[k] 1 =
      ⁅1 ⊗ₜ[k] ι k x + ι k x ⊗ₜ[k] 1, 1 ⊗ₜ[k] ι k y + ι k y ⊗ₜ[k] 1⁆
    rw [LieHom.map_lie]
    simp only [Ring.lie_def, tmul_sub, sub_tmul, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    abel

/-- The coproduct extending the primitive formula. -/
def envelopingComul : U →ₐ[k] U ⊗[k] U := lift k (primitiveLieHom k L)

/-- The augmentation, zero on Lie generators. -/
def envelopingCounit : U →ₐ[k] k := lift k (0 : L →ₗ⁅k⁆ k)

theorem envelopingComul_ι (x : L) : envelopingComul k L (ι k x) =
    1 ⊗ₜ[k] ι k x + ι k x ⊗ₜ[k] 1 :=
  lift_ι_apply k (primitiveLieHom k L) x

theorem envelopingCounit_ι (x : L) : envelopingCounit k L (ι k x) = 0 :=
  lift_ι_apply k (0 : L →ₗ⁅k⁆ k) x

/-- The bialgebra of EGNO 5.5.1 on any Lie algebra over a commutative ring. -/
instance instBialgebra : Bialgebra k U := by
  refine Bialgebra.ofAlgHom (envelopingComul k L) (envelopingCounit k L) ?_ ?_ ?_
  · apply algHom_ext_ι k
    intro x
    simp only [AlgHom.comp_apply, envelopingComul_ι, map_add, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
    abel
  · apply algHom_ext_ι k
    intro x
    simp only [AlgHom.comp_apply, envelopingComul_ι, map_add, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply, envelopingCounit_ι, zero_tmul, add_zero]
    rfl
  · apply algHom_ext_ι k
    intro x
    simp only [AlgHom.comp_apply, envelopingComul_ι, map_add, Algebra.TensorProduct.map_tmul,
      map_one, AlgHom.id_apply, envelopingCounit_ι, tmul_zero, zero_add]
    rfl

variable {L}

@[simp] theorem comul_ι (x : L) : Coalgebra.comul (R := k) (ι k x) =
    1 ⊗ₜ[k] ι k x + ι k x ⊗ₜ[k] 1 := envelopingComul_ι k L x

@[simp] theorem counit_ι (x : L) : Coalgebra.counit (R := k) (ι k x) = 0 :=
  envelopingCounit_ι k L x

theorem isPrimitiveElem_ι (x : L) : Bialgebra.IsPrimitiveElem k (ι k x) :=
  ⟨counit_ι k x, comul_ι k x⟩

variable (L)

/-- The primitive coproduct is invariant under exchange of its factors. -/
instance instIsCocomm : Coalgebra.IsCocomm k U where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm k U U).toAlgHom.comp (envelopingComul k L) =
        envelopingComul k L := by
      apply algHom_ext_ι k
      intro x
      rw [AlgHom.comp_apply, envelopingComul_ι, map_add]
      exact add_comm _ _
    exact congrArg AlgHom.toLinearMap h

/-- Negating the inclusion gives a Lie map into the opposite algebra. -/
def negOpLieHom : L →ₗ⁅k⁆ Uᵐᵒᵖ where
  toLinearMap := (MulOpposite.opLinearEquiv k).toLinearMap.comp (-(ι k (L := L)).toLinearMap)
  map_lie' {x y} := by
    change MulOpposite.op (-ι k ⁅x, y⁆) =
      ⁅MulOpposite.op (-ι k x), MulOpposite.op (-ι k y)⁆
    rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def]
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_sub, MulOpposite.unop_mul,
      neg_mul_neg, neg_sub]

/-- The antipode as an algebra homomorphism to the opposite algebra. -/
def envelopingAntipode : U →ₐ[k] Uᵐᵒᵖ := lift k (negOpLieHom k L)

theorem envelopingAntipode_ι (x : L) :
    envelopingAntipode k L (ι k x) = MulOpposite.op (-ι k x) :=
  lift_ι_apply k (negOpLieHom k L) x

/-- The enveloping algebra is a Hopf algebra, with antipode negating the
Lie generators and reversing the order in every product. -/
instance instHopfAlgebra : HopfAlgebra k U := by
  refine HopfAlgebra.ofAntipodeOfAdjoin (envelopingAntipode k L) (adjoin_range_ι k L) ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [comul_ι, counit_ι]
    simp only [map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, envelopingAntipode_ι, map_one, map_zero]
    change (1 : U) * ι k x + (-ι k x) * 1 = 0
    rw [one_mul, mul_one, add_neg_cancel]
  · rintro _ ⟨x, rfl⟩
    rw [comul_ι, counit_ι]
    simp only [map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, envelopingAntipode_ι, map_one, map_zero]
    change (1 : U) * (-ι k x) + ι k x * 1 = 0
    rw [one_mul, mul_one, neg_add_cancel]

@[simp] theorem antipode_ι {L : Type*} [LieRing L] [LieAlgebra k L] (x : L) :
    HopfAlgebra.antipode k (ι k x) = -ι k x :=
  congrArg MulOpposite.unop (envelopingAntipode_ι k L x)

end UniversalEnvelopingAlgebra
