/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:51:02 +08:00
-/
module

public import CatLib.Classification.RankFive.RepD14.Action
public import CatLib.Classification.RankFive.Integral.RepresentationRows
public import CatLib.Classification.Pointed.DihedralModel
import CatLib.FusionCategory.Grading.PrimePowerTransfer
public import CatLib.TensorCategory.Equivalence.BraidedModels

/-! # Braided and ribbon equivalence classes of the order-fourteen dihedral rule

The two lines form a transparent Tannakian subcategory. Its quotient
has prime dimension seven. After identifying the quadratic form, the
three possible equivariantizations are distinguished by their twists.
All have the ordinary dihedral representation category as tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepD14
open CategoryTheory MonoidalCategory LowRankPointed GeneralizedDihedral
open PointedBraiding AbelianThreeCocycle ClosedSimpleClasses FusionTable TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

local notation "R" => IntegralRule.repD14
local notation "T" => RankFive.table RankFive.Model.repD14

theorem support : (T).DiagonalSupport := (R).diagonal (by decide) (by decide)

theorem model_tensor (t : Fin 3) :
    IsTensorEquivalent ℂ (action t).Model (FDRep ℂ (DihedralGroup 7)) :=
  (action t).dihedral_tensor (by decide) (by decide) card_seven
    ((action t).not_pointed_of_free (Cyclic.gen 7) (by
      change ∀ g, inversion Seven g (Cyclic.gen 7) = Cyclic.gen 7 → g = 1
      decide +kernel) (by decide))

theorem model_table (t : Fin 3) :
    ∃ e : Fin 5 ≃ SimpleClass (action t).Model, categoryTable ℂ e = T := by
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ..).mp (model_tensor t).symm
  obtain ⟨e,he⟩ := (R).group_table
  exact ⟨_,(categoryTable_of_equivalence (k := ℂ) E e).trans he⟩

def realization (t : Fin 3) : RibbonRealization.{1,0} ℂ (table_laws .repD14) :=
  .ofTable ℂ _ _ (model_table t).choose (model_table t).choose_spec (action t).ribbon

theorem model_separated (s t : Fin 3)
    (h : Nonempty (LinearBraidedEquivalence ℂ (action s).Model (action t).Model)) : s = t :=
  separated s t ((action s).maps_spin (action t) h.some)
    ((action t).maps_spin (action s) h.some.symm)

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)
include h

theorem pointed_mass [Fintype (SimpleClass C)] : (invertibles ℂ C).fpDim = Nat.card Two := by
  have z : Finset.univ.filter (invertibles ℂ C).mem = {e 0, e 1} := by
    ext x
    obtain ⟨i,rfl⟩ := e.surjective x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,e.injective.eq_iff]
    exact ((R).invertible_iff h i).trans ((by decide +kernel :
      ∀ j, (R).degrees j = 1 ↔ j = 0 ∨ j = 1) i)
  rw [fpDim_eq_sum,z,show Nat.card Two = 2 from Nat.card_zmod 2]
  have ne : e 0 ∉ ({e 1} : Finset (SimpleClass C)) := fun he =>
    (by decide : (0 : Fin 5) ≠ 1) (e.injective (Finset.mem_singleton.mp he))
  rw [Finset.sum_insert ne,Finset.sum_singleton,(R).dimension h,(R).dimension h]
  norm_num [IntegralRule.degrees]

theorem not_nondegenerate : ¬ IsMugerNondegenerate C := by
  intro nd
  have inv := ((R).invertible_iff h 1).mpr (by decide)
  have tr := support.transparent h (show (invertibles ℂ C).mem (e 1) from inv)
  have eq := (isMugerNondegenerate_iff ℂ).mp nd (e 1) (fun j => tr j.rep trivial)
  exact (by decide : (1 : Fin 5) ≠ 0)
    (e.injective (eq.trans ((table_laws .repD14).simple_labels ℂ e h).1.symm))

theorem braided_model :
    ∃ t, Nonempty (LinearBraidedEquivalence ℂ C (action t).Model) := by
  let := Fintype.ofEquiv (Fin 5) e
  have dims (i : SimpleClass C) (ne : ¬ IsTensorInvertible i.rep) :
      fusionFPDim ℂ i.rep = Nat.card Two := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [(R).dimension h,show Nat.card Two = 2 from Nat.card_zmod 2]
    rw [(R).invertible_iff h] at ne
    exact_mod_cast (by decide : ∀ a, (R).degrees a ≠ 1 → (R).degrees a = 2) j ne
  have tan := support.pointed_tannakian h (e 2) ((R).pointed_fixes h 2 (by decide +kernel))
  have total : fusionGlobalFPDim (C := C) ℂ / Nat.card Two = Nat.card Seven := by
    rw [(R).total h,card_seven,show Nat.card Two = 2 from Nat.card_zmod 2]
    norm_num [IntegralRule.order]
  obtain ⟨t,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ :=
    IsometricAction.prime_reduction action dims
      (by rw [show Nat.card Two = 2 from Nat.card_zmod 2]; decide)
      (support.transparent h) tan (pointed_mass h) total
      (by
        intro D _ _ J _ _ dom d
        let := SimpleClass.fintype ℂ D
        exact FusionGrading.pointed_of_prime_globalFPDim_of_charZero ℂ
          (by rw [card_seven]; decide : (Nat.card Seven).Prime) d) marks
  exact ⟨t,q⟩

theorem braided_normal_form :
    ∃! t, Nonempty (LinearBraidedEquivalence ℂ C (action t).Model) :=
  LinearBraidedEquivalence.existsUnique_model (fun i => (action i).Model) model_separated (braided_model h)

theorem ribbon_normal_form (s : RibbonStructure C) :
    ∃! t, IsRibbonEquivalent ℂ s.θ (action t).ribbon.θ :=
  (s.existsUnique_model_iff_of_unique_pivot (fun i => (action i).Model) ℂ (fun i => (action i).ribbon)
    (support.unique_pivot h)).mpr (braided_normal_form h)

theorem tensor : IsTensorEquivalent ℂ C (FDRep ℂ (DihedralGroup 7)) := by
  obtain ⟨t,E⟩ := braided_model h
  exact ((isBraidedEquivalent_iff_nonempty ..).mpr E).isTensorEquivalent.trans (model_tensor t)

end

theorem models : BraidedModels realization :=
  ⟨fun Q => braided_model Q.table_eq, model_separated⟩

def braidedClasses :
    Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repD14)) ≃ Fin 3 :=
  models.braidedClasses

def ribbonClasses :
    Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repD14)) ≃ Fin 3 :=
  models.ribbonClasses support

theorem card_braided :
    Nat.card (Quotient (BraidedRealization.braidedSetoid.{1,0} ℂ (table_laws .repD14))) = 3 :=
  models.card_braided.trans (Nat.card_fin _)

theorem card_ribbon :
    Nat.card (Quotient (RibbonRealization.ribbonSetoid.{1,0} ℂ (table_laws .repD14))) = 3 :=
  (models.card_ribbon support).trans (Nat.card_fin _)

theorem forgetRibbon_bijective :
    Function.Bijective (RibbonRealization.forgetRibbon.{1,0} ℂ (table_laws .repD14)) :=
  models.forget_bijective support

end CatLib.RankFive.RepD14
