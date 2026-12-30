/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:14:35 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.SymmetricRecognition
public import CatLib.Models.RankFive.GroupRecognition
public import CatLib.FusionCategory.Braid.ConstantTwist
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral

/-! # Braided and ribbon categories with the fusion table of the alternating group on five letters -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepA5
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

local notation "R" => IntegralRule.repA5

theorem support : (R).table.DiagonalSupport := (R).diagonal (by decide) (by decide)

theorem recognized : (R).Recognized := by
  intro G g fin order z c
  exact alternating_five_of_centerless z c order

section

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

/-- The square of every nonunit simple meets the degree-five label,
whose own square contains every simple. -/
theorem full_of_nonunit (S : ClosedSimpleClasses ℂ C) {i : Fin 5}
    (ne : i ≠ 0) (hi : S.mem (e i)) : S = ⊤ := by
  have big : S.mem (e 4) := by
    apply S.mul _ _ _ hi hi
    change categoryTable ℂ e i i 4 ≠ 0
    rw [h]
    exact (by decide : ∀ j, j ≠ 0 → (R).table j j 4 ≠ 0) i ne
  apply top_unique
  intro z _
  obtain ⟨j,rfl⟩ := e.surjective z
  apply S.mul _ _ _ big big
  change categoryTable ℂ e 4 4 j ≠ 0
  rw [h]
  exact (by decide : ∀ j, (R).table 4 4 j ≠ 0) j

end

section

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

/-- A nondegenerate braiding would give nine dividing sixty. Any
nontrivial transparent simple has the degree-five label in its square,
and the latter's square has full support. -/
theorem symmetric : ∀ X Y : C, Centralizes X Y := by
  let := Fintype.ofEquiv _ e
  obtain ⟨r,_⟩ := (R).exists_positive h
  have weak : IsWeaklyIntegralFusion (C := C) ℂ :=
    ⟨(R).order, by rw [Int.cast_natCast, (R).total h]⟩
  have deg : ¬ IsMugerNondegenerate C := by
    intro nd
    have div : 9 ∣ (R).order := modular_square_dvd_global r
      (r.isModular_iff_isMugerNondegenerate.mpr nd) weak (e 1) ((R).total h)
      (by rw [(R).dimension h]; norm_num [IntegralRule.degrees])
    exact (by decide : ¬ 9 ∣ (R).order) div
  rw [isMugerNondegenerate_iff ℂ] at deg
  push Not at deg
  obtain ⟨i, hi, ne⟩ := deg
  obtain ⟨i,rfl⟩ := e.surjective i
  have notzero : i ≠ 0 := fun t => ne ((congrArg e t).trans ((R).laws.simple_labels ℂ e h).1)
  let Z := centralizerClasses ℂ (⊤ : ObjectProperty C)
  have tr : Z.mem (e i) := (transparent_iff_simple ℂ _).mpr hi
  have full : braidedCentralizer (⊤ : ObjectProperty C) = ⊤ := by
    rw [← centralizerClasses_property ℂ]
    change Z.property = ⊤
    rw [full_of_nonunit h Z notzero tr,
      ClosedSimpleClasses.property_top]
  intro X Y
  exact (show braidedCentralizer (⊤ : ObjectProperty C) X from by rw [full]; trivial) Y trivial

theorem braided_normal_form :
    Nonempty (LinearBraidedEquivalence ℂ C (FDRep ℂ (R).group)) :=
  (R).ordinary h support (symmetric h) recognized

end

theorem models : BraidedModels (R).symmetricModel :=
  (R).symmetric_models support (fun P => symmetric P.table_eq) recognized

def braidedClasses :
    Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repA5)) ≃ Unit :=
  models.braidedClasses

def ribbonClasses :
    Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repA5)) ≃ Unit :=
  models.ribbonClasses support

theorem card_braided :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repA5))) = 1 :=
  models.card_braided.trans (by simp)

theorem card_ribbon :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repA5))) = 1 :=
  (models.card_ribbon support).trans (by simp)

theorem forgetRibbon_bijective :
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repA5)) :=
  models.forget_bijective support

end CatLib.RankFive.RepA5
