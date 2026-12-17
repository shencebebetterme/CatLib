/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:41:13 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.Presentation

/-! # Extending an internal action to the smash product (EGNO 7.8.32(ii)) -/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory MonoidalCategory MonObj MonoidalLeftAction FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
    {A : FiniteModuleRep k H} [MonObj A] {B : Type*} [Ring B] [Algebra k B]
    (s : SmashProductPresentation A B)

variable (P : LeftActionModules (FiniteModuleRep k H) A)

/-- The A-action on the underlying vector space. -/
def act : A.V →ₗ[k] Module.End k P.A.V :=
  TensorProduct.curry (R := k) (M := A.V) (N := P.A.V) P.a.hom.hom

theorem act_one : act P (η[A].hom.hom (1 : k)) = 1 := by
  let := LeftActionModules.action P
  ext x
  have eq := ModObj.one_smul (M := A) P.A
  exact congrArg (fun f : tensor (unit k H) P.A ⟶ P.A =>
    f.hom.hom ((1 : k) ⊗ₜ[k] x)) eq |>.trans (one_smul k x)

theorem act_mul (a b : A.V) :
    act P (μ[A].hom.hom (a ⊗ₜ[k] b)) = act P a * act P b := by
  let := LeftActionModules.action P
  ext x
  exact congrArg (fun f : tensor (tensor A A) P.A ⟶ P.A =>
    f.hom.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] x)) (ModObj.mul_smul (M := A) P.A)

/-- The H-linearity of the structure arrow is the cross relation. -/
theorem act_cross (h : H) (a : A.V) {ι : Type*} (r : Coalgebra.Repr k h ι) :
    P.A.ρ h * act P a = ∑ i ∈ r.index, act P (A.ρ (r.left i) a) * P.A.ρ (r.right i) := by
  ext x
  have e := P.a.comm h (a ⊗ₜ[k] x)
  change P.a.hom.hom ((tensor A P.A).ρ h (a ⊗ₜ[k] x)) = P.A.ρ h (act P a x) at e
  rw [tensor_ρ_apply_tmul, ← r.eq, map_sum, map_sum] at e
  rw [LinearMap.sum_apply, Module.End.mul_apply, ← e]
  exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.map_tmul]; rfl

/-- The ordered action of A followed, in multiplication order, by H. -/
def extendLinear : B →ₗ[k] Module.End k P.A.V :=
  (TensorProduct.lift ((LinearMap.mul k (Module.End k P.A.V)).compl₁₂
    (act P) P.A.ρ.toLinearMap)).comp s.normal.symm.toLinearMap

@[simp] theorem extendLinear_product (a : A.V) (h : H) :
    s.extendLinear P (s.left a * s.right h) = act P a * P.A.ρ h := by
  rw [← s.normal_tmul, extendLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

@[simp] theorem extendLinear_left (a : A.V) : s.extendLinear P (s.left a) = act P a := by
  simpa using s.extendLinear_product P a 1

@[simp] theorem extendLinear_right (h : H) : s.extendLinear P (s.right h) = P.A.ρ h := by
  simpa [s.left_one, act_one] using s.extendLinear_product P (η[A].hom.hom (1 : k)) h

/-- Induction on the normal form reduces linear identities to ordered products. -/
@[elab_as_elim] theorem induction {motive : B → Prop} (b : B)
    (product : ∀ a h, motive (s.left a * s.right h))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive b := by
  obtain ⟨t, rfl⟩ := s.normal.surjective b
  induction t using TensorProduct.inductionOn with
  | tmul a h => rw [s.normal_tmul]; exact product a h
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem extendLinear_mul (x y : B) :
    s.extendLinear P (x * y) = s.extendLinear P x * s.extendLinear P y := by
  induction x using s.induction with
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | product a h =>
    induction y using s.induction with
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | product b t =>
      let r := Coalgebra.Repr.arbitrary k h
      rw [s.extendLinear_product, s.extendLinear_product,
        _root_.mul_assoc, ← _root_.mul_assoc (s.right h), s.cross h b r, Finset.sum_mul, Finset.mul_sum,
        map_sum, _root_.mul_assoc, ← _root_.mul_assoc (P.A.ρ h), act_cross P h b r, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.mul_assoc (s.left _), ← map_mul, ← _root_.mul_assoc, ← s.left_mul, s.extendLinear_product,
        act_mul, map_mul, _root_.mul_assoc, _root_.mul_assoc]

/-- The internal module becomes a representation of the actual smash algebra. -/
def extend : FiniteModuleRep k B where
  V := P.A.V
  ρ := AlgHom.ofLinearMap (s.extendLinear P)
    (by simpa using s.extendLinear_right P 1) (s.extendLinear_mul P)

end CatLib.SmashProductPresentation
