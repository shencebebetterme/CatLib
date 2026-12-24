/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:29:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.Equivalence

/-! # Functoriality of the smash product
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]
open FiniteModuleRep MonObj
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H
variable {A B : FiniteModuleRep k H} [MonObj A] [MonObj B]
  {D E : Type*} [Ring D] [Algebra k D] [Ring E] [Algebra k E]
  (s : SmashProductPresentation A D) (t : SmashProductPresentation B E)
  (f : A ⟶ B) [IsMonHom f]

/-- In normal coordinates a map of smash products acts on the first factor. -/
def mapLinear : D →ₗ[k] E :=
  t.normal.toLinearMap ∘ₗ f.hom.hom.rTensor H ∘ₗ s.normal.symm.toLinearMap

omit [IsMonHom f] in
theorem mapLinear_product (a : A.V) (h : H) :
    mapLinear s t f (s.left a * s.right h) = t.left (f.hom.hom a) * t.right h := by
  rw [← s.normal_tmul, mapLinear, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul]
  exact t.normal_tmul _ _

include f in
theorem on_unit : f.hom.hom (η[A].hom.hom (1 : k)) = η[B].hom.hom (1 : k) :=
  congrArg (fun u => u.hom.hom (1 : k)) (IsMonHom.one_hom f)

theorem on_mul (a b : A.V) :
    f.hom.hom (μ[A].hom.hom (a ⊗ₜ[k] b)) = μ[B].hom.hom (f.hom.hom a ⊗ₜ[k] f.hom.hom b) :=
  congrArg (fun u => u.hom.hom (a ⊗ₜ[k] b)) (IsMonHom.mul_hom f)

theorem mapLinear_mul (x y : D) :
    mapLinear s t f (x * y) = mapLinear s t f x * mapLinear s t f y := by
  induction x using s.induction with
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | product a h =>
    induction y using s.induction with
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | product b l =>
      let r := Coalgebra.Repr.arbitrary k h
      rw [mapLinear_product, mapLinear_product, _root_.mul_assoc, ← _root_.mul_assoc (s.right h),
        s.cross h b r, Finset.sum_mul, Finset.mul_sum, map_sum,
        _root_.mul_assoc, ← _root_.mul_assoc (t.right h), t.cross h _ r, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.mul_assoc (s.left _), ← map_mul, ← _root_.mul_assoc, ← s.left_mul,
        mapLinear_product, on_mul, f.comm, t.left_mul, map_mul, _root_.mul_assoc, _root_.mul_assoc]

/-- The algebra homomorphism induced by an internal algebra map. -/
def map : D →ₐ[k] E :=
  AlgHom.ofLinearMap (mapLinear s t f)
    (by simpa only [s.left_one, on_unit f, t.left_one, map_one, _root_.mul_one] using
      mapLinear_product s t f (η[A].hom.hom (1 : k)) 1) (mapLinear_mul s t f)

theorem map_product (a : A.V) (h : H) :
    map s t f (s.left a * s.right h) = t.left (f.hom.hom a) * t.right h :=
  mapLinear_product s t f a h

@[simp] theorem map_left (a : A.V) : map s t f (s.left a) = t.left (f.hom.hom a) := by
  simpa only [map_one, _root_.mul_one] using map_product s t f a 1

@[simp] theorem map_right (h : H) : map s t f (s.right h) = t.right h := by
  simpa only [s.left_one, on_unit f, t.left_one, _root_.one_mul] using
    map_product s t f (η[A].hom.hom (1 : k)) h

end CatLib.SmashProductPresentation
