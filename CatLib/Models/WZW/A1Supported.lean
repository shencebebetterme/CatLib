/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:02:23 +08:00
-/
module

public import CatLib.Modular.WZW.A1Dual
public import CatLib.Modular.WZW.A1FusionStep
public import CatLib.Modular.WZW.ProjectedTwist
public import CatLib.FusionCategory.PathRule
public import CatLib.TensorCategory.Ribbon.Supported
public import CatLib.Models.SlTwo.Table

/-! # The ribbon fusion subcategory of the type A₁ negligible quotient

The fundamental tensor rule suffices for tensor closure. It gives all
multiplicities by the Chebyshev recurrence with the associative numerical
Clebsch–Gordan table. Only the surviving alcove simples enter the full
subcategory, regardless of other simples in the ambient quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A1Step
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance] DynkinType.projectedTensorCategoryA1 Abelian.hasFiniteBiproducts
local notation "A₁" => DynkinType.A 1 le_rfl
variable (k : ℕ)

/-- The surviving alcove classes in the ambient quotient. -/
abbrev S := Set.range (Weight.projectedAlcoveClassesA1 k)

/-- The additive full subcategory of the quotient supported on the alcove. -/
abbrev Supported := (simpleSupport (S k)).FullSubcategory

abbrev alcove (i : Fin (k+1)) := ((Weight.equivA1 k).symm i).projectedAlcoveA1

def repIso (a : Weight A₁ k) :
    (Weight.projectedAlcoveClassesA1 k a).rep ≅ a.projectedAlcoveA1 :=
  SimpleClass.repOfIso a.projectedAlcoveA1

theorem mem (a : Weight A₁ k) : simpleSupport (S k) a.projectedAlcoveA1 :=
  simpleSupport.range_mem (Weight.projectedAlcoveClassesA1 k)
    Weight.projectedAlcoveA1 (repIso k) a

private theorem row (hk : 0 < k) (b c : Fin (k+1)) :
    SlTwo.table k ⟨1, Nat.succ_lt_succ hk⟩ b c =
      if c.val + 1 = b.val ∨ b.val + 1 = c.val then 1 else 0 :=
  (SlTwo.fusion_comm k _ _ _).trans (SlTwo.fusion_one_right hk b c)

/-- No object outside the alcove occurs in these products. -/
theorem tensor_mem (a b : Weight A₁ k) :
    simpleSupport (S k) (a.projectedAlcoveA1 ⊗ b.projectedAlcoveA1) := by
  have e := FusionTable.PathRule.support (SlTwo.table k) (SlTwo.table_laws k) (row k)
    ℂ (alcove k) (zeroIso k) (rule k).interior (rule k).wall (S k) (fun i => mem k _)
    (Weight.equivA1 k a) (Weight.equivA1 k b)
  simpa only [alcove, Equiv.symm_apply_apply] using e

theorem projected_multiplicity (a b c : Weight A₁ k) :
    Module.finrank ℂ (c.projectedAlcoveA1 ⟶ a.projectedAlcoveA1 ⊗ b.projectedAlcoveA1) =
      SlTwo.fusion k (Weight.equivA1 k a) (Weight.equivA1 k b) (Weight.equivA1 k c) := by
  have inj : Function.Injective (fun i => SimpleClass.of (alcove k i)) :=
    (Weight.projectedAlcoveClassesA1 k).injective.comp (Weight.equivA1 k).symm.injective
  obtain ⟨i,rfl⟩ := (Weight.equivA1 k).symm.surjective a
  obtain ⟨j,rfl⟩ := (Weight.equivA1 k).symm.surjective b
  obtain ⟨l,rfl⟩ := (Weight.equivA1 k).symm.surjective c
  exact FusionTable.PathRule.finrank (SlTwo.table k) (SlTwo.table_laws k) (row k)
    ℂ (alcove k) (zeroIso k) (rule k).interior (rule k).wall inj i j l

theorem closed : simpleSupport.Closed (S k) :=
  simpleSupport.Closed.ofRange (Weight.projectedAlcoveClassesA1 k)
    Weight.projectedAlcoveA1 (repIso k) (Weight.vacuum A₁ k) (vacuumIso k)
    (fun a => ⟨a, ⟨dualIso k a⟩⟩) (tensor_mem k)

/-- The intrinsic ribbon fusion structure inherited from the quotient. -/
instance ribbonFusion :
    RibbonFusionCategory ℂ (Supported k) :=
  simpleSupport.ribbonFusion ℂ (S k) (DynkinType.projected_semisimple_A1 k) (closed k)
    (DynkinType.projectedRibbonA1 k)

def line (a : Weight A₁ k) : Supported k :=
  ⟨a.projectedAlcoveA1, mem k a⟩

def labels : Weight A₁ k ≃ SimpleClass (Supported k) :=
  (Equiv.ofInjective _ (Weight.projectedAlcoveClassesA1 k).injective).trans
    (simpleSupport.labelEquiv (S k) (DynkinType.projected_semisimple_A1 k))

def lineIso (a : Weight A₁ k) : (labels k a).rep ≅ line k a :=
  (simpleSupport (S k)).isoMk
    (simpleSupport.labelIso (S k) (DynkinType.projected_semisimple_A1 k)
      ⟨Weight.projectedAlcoveClassesA1 k a, Set.mem_range_self a⟩ ≪≫ repIso k a)

instance simple_line (a : Weight A₁ k) : Simple (line k a) :=
  Simple.of_iso (lineIso k a).symm

theorem rank : Nat.card (SimpleClass (Supported k)) = k + 1 := by
  rw [← Nat.card_congr (labels k), Nat.card_eq_fintype_card, Weight.card_A1]

theorem multiplicity (a b c : Weight A₁ k) :
    Module.finrank ℂ (line k c ⟶ line k a ⊗ line k b) =
      SlTwo.fusion k (Weight.equivA1 k a) (Weight.equivA1 k b) (Weight.equivA1 k c) := by
  let e : (line k c ⟶ line k a ⊗ line k b) ≃ₗ[ℂ]
      (c.projectedAlcoveA1 ⟶ a.projectedAlcoveA1 ⊗ b.projectedAlcoveA1) :=
    InducedCategory.homLinearEquiv
  exact e.finrank_eq.trans (projected_multiplicity k a b c)

theorem trace_line (a : Weight A₁ k) :
    ((RibbonCategory.ribbon (C := Supported k)).trace (𝟙 (line k a))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ (Supported k)) := by
  exact (simpleSupport (S k)).ι.map_injective a.projectedAlcoveA1_dimension

theorem twist_line (a : Weight A₁ k) :
    (RibbonCategory.ribbon (C := Supported k)).θ.hom.app (line k a) =
      a.twist • 𝟙 (line k a) := by
  exact (simpleSupport (S k)).ι.map_injective a.projectedAlcoveA1_twist

end CatLib.WZW.A1Step
