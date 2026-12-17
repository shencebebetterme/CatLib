/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:26:52 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.AbelianWeights

/-! # Transporting representations to the modified group -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A
variable {V U : FDRep ℂ G}
local notation "C" => FDRep ℂ G
namespace System
variable {D} (S : D.System) [Finite G]
attribute [local instance] Fintype.ofFinite
local notation "T" => S.Twist
local notation "F" => S.functor

def operator (V : C) (x : T) : Module.End ℂ V :=
  V.ρ (S.label x) ∘ₗ ∑ χ : W, (S.u (D.q (S.label x)) χ : ℂ) • D.proj V χ

theorem on_weight (x : T) {χ : W} {v : V} (h : D.Weight χ v) :
    S.operator V x v = (S.u (D.q (S.label x)) χ : ℂ) • V.ρ (S.label x) v := by
  simp [operator, h.proj]

theorem operator_subgroup (V : C) (a : D.A) : S.operator V (S.inclusion a) = V.ρ a.val := by
  apply D.weight_ext
  intro χ v h
  rw [on_weight S _ h, label_inclusion, q_subgroup, S.unit, Units.val_one, one_smul]

def twisted (V : C) : Representation ℂ (T) V where
  toFun := S.operator V
  map_one' := by
    rw [← map_one S.inclusion, operator_subgroup,Subgroup.coe_one,map_one]
  map_mul' x y := by
    apply D.weight_ext
    intro χ v h
    have e := h.translate (S.label x * S.label y)
    rw [map_mul D.q] at e
    rw [Module.End.mul_apply, on_weight S y h, map_smul, on_weight S x (h.translate (S.label y)),
      on_weight S _ h, q_mul,label_mul,map_mul V.ρ, Module.End.mul_apply,e _,
      correction_spec,map_mul V.ρ,Module.End.mul_apply,smul_smul,smul_smul,
      ← Units.val_mul,← Units.val_mul,mul_div_cancel,mul_comm]

def functor : C ⥤ FDRep ℂ (T) where
  obj V := FDRep.of (S.twisted V)
  map {V U} f := {
    hom := f.hom
    comm x := by
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      change f.hom.hom.hom ∘ₗ S.operator V x = S.operator U x ∘ₗ f.hom.hom.hom
      apply D.weight_ext
      intro χ v h
      simp only [LinearMap.comp_apply, on_weight S _ h, map_smul, on_weight S _ (h.map f)]
      exact congrArg (fun p => (S.u (D.q (S.label x)) χ : ℂ) • p.hom.hom v)
        (f.comm (S.label x)) }

instance : (F).Linear ℂ where
  map_smul _ _ := rfl

instance : (F).Faithful where
  map_injective h := Action.hom_ext _ _ (congrArg (fun p => p.hom) h)

instance : (F).Full where
  map_surjective {V U} f := by
    let l : V →ₗ[ℂ] U := f.hom.hom.hom
    have eq (x : T) (v : V) : l (S.operator V x v) = S.operator U x (l v) :=
      congrArg (fun p => p.hom.hom v) (f.comm x)
    refine ⟨⟨f.hom,fun x => ?_⟩,Action.hom_ext _ _ rfl⟩
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    change l ∘ₗ V.ρ x = U.ρ x ∘ₗ l
    apply D.weight_ext
    intro χ v h
    have hw : D.Weight χ (V := U) (l v) := by
      intro a
      have e := eq (S.inclusion a) v
      rw [operator_subgroup,operator_subgroup,h a,map_smul] at e
      exact e.symm
    have e := eq (S.label.symm x) v
    rw [on_weight S _ h, map_smul, on_weight S _ hw, Equiv.apply_symm_apply] at e
    exact smul_right_injective _ (Units.ne_zero _) e

end System
end Datum
end CatLib.Isocategorical
