/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:34:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Skew.Coalgebra

/-! # Smash product with a group acting by Hopf algebra automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.SkewHopf
open SkewMonoidAlgebra Coalgebra HopfAlgebra
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (k : Type*) [Field k] {A F : Type*} [Ring A] [Group F]
variable [MulSemiringAction F A]
local notation "H" => SkewMonoidAlgebra A F

section
variable [Algebra k A] [SMulCommClass F k A]

def act (g : F) : A →ₗ[k] A where
  toFun a := g • a
  map_add' := smul_add g
  map_smul' := smul_comm g

@[simp] theorem act_apply (g : F) (a : A) : act k g a = g • a := rfl

theorem place_mul (g h : F) (v w : A ⊗[k] A) :
    TensorProduct.map (place k (g*h)) (place k (g*h))
        (v * TensorProduct.map (act k g) (act k g) w) =
      TensorProduct.map (place k g) (place k g) v * TensorProduct.map (place k h) (place k h) w := by
  induction v with
  | add a b ha hb => simp only [map_add,add_mul,ha,hb]
  | tmul a b =>
    induction w with
    | add x y hx hy => simp only [map_add,mul_add,hx,hy]
    | tmul x y =>
      simp only [TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,place_apply,
        act_apply,single_mul_single]
end

section
variable [Bialgebra k A] [SMulCommClass F k A]

/-- Compatibility with the coalgebra in addition to the algebra action. -/
class Compatible (F A : Type*) [Group F] [Ring A] [Bialgebra k A]
    [MulSemiringAction F A] [SMulCommClass F k A] : Prop where
  counit_smul (g : F) (a : A) : counit (R := k) (g • a) = counit (R := k) a
  comul_smul (g : F) (a : A) : comul (R := k) (g • a) =
    TensorProduct.map (act k g) (act k g) (comul a)

variable [Compatible k F A]

scoped instance bialgebra : Bialgebra k (H) := by
  refine Bialgebra.mk' _ _ ?_ ?_ ?_ ?_
  · rw [one_def,counit_single,Bialgebra.counit_one]
  · intro a b
    induction a with
    | add x y hx hy => simp only [add_mul,map_add,hx,hy]
    | single g x =>
      induction b with
      | add y z hy hz => simp only [mul_add,map_add,hy,hz]
      | single h y =>
        rw [single_mul_single,counit_single,counit_single,counit_single,Bialgebra.counit_mul,
          Compatible.counit_smul]
  · rw [one_def,comul_single,Bialgebra.comul_one,Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul]
    rfl
  intro a b
  induction a with
  | add x y hx hy => simp only [add_mul,map_add,hx,hy]
  | single g x =>
    induction b with
    | add y z hy hz => simp only [mul_add,map_add,hy,hz]
    | single h y =>
      rw [single_mul_single,comul_single,comul_single,comul_single,Bialgebra.comul_mul,
        Compatible.comul_smul,place_mul]

end

variable [HopfAlgebra k A] [SMulCommClass F k A]

def inverse : (H) →ₗ[k] (H) :=
  extend k fun g => place k g⁻¹ ∘ₗ act k g⁻¹ ∘ₗ antipode k

@[simp] theorem inverse_single (g : F) (a : A) :
    inverse k (single g a) = single g⁻¹ (g⁻¹ • antipode k a) := by simp [inverse]

variable [Compatible k F A]

scoped instance hopfAlgebra : HopfAlgebra k (H) where
  antipode := inverse k
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext
    intro z
    induction z with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single g a =>
      have e (t : A ⊗[k] A) :
          LinearMap.mul' k (H) ((inverse k).rTensor (H)
            (TensorProduct.map (place k g) (place k g) t)) =
          place k (1 : F) (act k g⁻¹ (LinearMap.mul' k A ((antipode k).rTensor A t))) := by
        induction t with
        | add u v hu hv => simp only [map_add,hu,hv]
        | tmul u v =>
          simp only [TensorProduct.map_tmul,LinearMap.rTensor_tmul,LinearMap.mul'_apply,
            place_apply,inverse_single,single_mul_single,inv_mul_cancel,act_apply,smul_mul']
      change LinearMap.mul' k (H) ((inverse k).rTensor (H) (comul (single g a))) =
        algebraMap k (H) (counit (single g a))
      rw [comul_single,e,mul_antipode_rTensor_comul_apply,counit_single,act_apply,
        Algebra.algebraMap_eq_smul_one,smul_comm,smul_one,place_apply]
      change _ = single 1 (algebraMap k A _)
      rw [Algebra.algebraMap_eq_smul_one]
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext
    intro z
    induction z with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single g a =>
      have e (t : A ⊗[k] A) :
          LinearMap.mul' k (H) ((inverse k).lTensor (H)
            (TensorProduct.map (place k g) (place k g) t)) =
          place k (1 : F) (LinearMap.mul' k A ((antipode k).lTensor A t)) := by
        induction t with
        | add u v hu hv => simp only [map_add,hu,hv]
        | tmul u v =>
          simp only [TensorProduct.map_tmul,LinearMap.lTensor_tmul,LinearMap.mul'_apply,
            place_apply,inverse_single,single_mul_single,mul_inv_cancel,smul_inv_smul]
      change LinearMap.mul' k (H) ((inverse k).lTensor (H) (comul (single g a))) =
        algebraMap k (H) (counit (single g a))
      rw [comul_single,e,mul_antipode_lTensor_comul_apply,counit_single]
      rfl

end CatLib.SkewHopf
