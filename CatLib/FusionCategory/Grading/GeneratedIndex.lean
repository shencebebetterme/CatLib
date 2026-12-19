/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:17:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PowerClasses

/-! # Universal grading and spectral index of a simple object -/

@[expose] public section
noncomputable section
namespace CatLib.powerClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option maxHeartbeats 800000
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
set_option backward.isDefEq.respectTransparency false
variable (X : C) [Simple X]
local notation "S" => powerClasses k X

/-- Theorem 4.1 with the spectrum taken in the whole category. -/
theorem power_modEq {Y : C} [Simple Y] {m n : ℕ}
    {f : Y ⟶ tensorPowerObject X m} {g : Y ⟶ tensorPowerObject X n}
    (hf : f ≠ 0) (hg : g ≠ 0) : m ≡ n [MOD tensorIndex k X] := by
  let := SimpleClass.fintype k (S).Category
  have closed := (S).isTensor
  have p (j : ℕ) : (S).property (tensorPowerObject X j) := by
    induction j with
    | zero => exact closed.unit
    | succ j ih => exact closed.tensor (mem k X) ih
  let := mono_of_nonzero_from_simple hf
  let Z : (S).Category := ⟨Y,closed.of_mono f (p m)⟩
  let : (S).property.ι.PreservesMonomorphisms :=
    (S).property.preservesMonomorphisms_ι_of_isNormalEpiCategory
  let : Simple Z := @Functor.simple_of_simple_obj _ _ _ _ _ _ (S).property.ι _ _ _ _ Z
    (inferInstanceAs (Simple Y))
  obtain ⟨u,hu⟩ := lift_power k X (Y := Z) (f := f) hf
  obtain ⟨v,hv⟩ := lift_power k X (Y := Z) (f := g) hg
  have h := (generates k X).power_modEq k hu hv
  rw [← (S).tensorIndex_obj] at h
  exact h

theorem index_dvd_order : tensorIndex k X ∣ simpleTensorOrder k X := by
  let := FusionCategory.simpleUnit (C := C) k
  obtain ⟨f,hf⟩ := (simpleTensorOrder_spec k X).1.2
  exact Nat.modEq_zero_iff_dvd.mp (power_modEq k X (n := 0) (g := 𝟙 (𝟙_ C))
    hf (id_nonzero _))

variable [Fintype (SimpleClass (powerClasses k X).Category)]
local notation "U" => fusionUniversalGradingGroup k (ClosedSimpleClasses.Category (powerClasses k X))
local notation "γ" => fusionUniversalGrading k (ClosedSimpleClasses.Category (powerClasses k X))

theorem index_eq_universalCard : tensorIndex k X = Nat.card U := by
  exact ((S).tensorIndex_obj (generator k X)).trans ((generates k X).index_eq_universalCard k)

/-- Burciu, Theorem 4.2, including a proper generated fusion subcategory. -/
def indexEquiv : Multiplicative (ZMod (tensorIndex k X)) ≃* U :=
  zmodMulEquivOfGenerator (g := (γ).degree (SimpleClass.of (generator k X)))
    (fun x => by rw [(generates k X).zpowers_degree k]; trivial) (index_eq_universalCard k X).symm

theorem indexEquiv_one :
    indexEquiv k X (Multiplicative.ofAdd 1) = (γ).degree (SimpleClass.of (generator k X)) := by
  simp [indexEquiv]
end CatLib.powerClasses
