/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:32:53 +08:00
-/
module

public import CatLib.Classification.ModelClasses
public import CatLib.Classification.Modular.WittReduction
public import CatLib.Classification.RankFive.LevelFourWitt

/-! # Nonminimal Witt representatives of rank five

The four braided classes admitting a proper condensation are exactly the
level-four models. Each of the two oriented order-three classes is the
image of precisely two such models.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular.Five
open CategoryTheory MonoidalCategory ModularRankModel LowRankPointed TensorCategory
open SlTwo SlTwo.LevelFour
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (m : r.IsModular ℂ) (h : Nat.card (SimpleClass C) = 5)

include m h in
theorem nonminimal_iff :
    ¬ IsCompletelyAnisotropic ℂ C ↔
      ∃ e : Weight 4 ≃ SimpleClass C, categoryTable ℂ e = SlTwo.table 4 := by
  constructor
  · intro bad
    have no (a : Label) (four : a.rank = 4)
        (E : Nonempty (LinearBraidedEquivalence ℂ a.Model C)) : False := by
      have e := a.rank_model.symm.trans (Nat.card_congr (SimpleClass.equivOfEquivalence E.some.equiv))
      omega
    rcases m.etale_classification (by omega) h.le with ⟨_,an⟩|⟨_,t⟩|⟨_,d|x|⟨e,_⟩⟩
    · exact (bad an).elim
    · exact (no Label.toric rfl t).elim
    · exact (no Label.doubleSemion rfl d).elim
    · exact x
    have four := (Nat.card_congr e.symm).trans (Nat.card_fin _)
    omega
  · rintro ⟨e,t⟩ an
    have := completelyAnisotropic_iff_card.mp an
    have := card_etale e t
    omega

variable (P : BraidedModel)
@[instance_reducible] def ribbon : RibbonStructure P.C :=
  (ribbons P.labels (rule P.toRealization)).symm ⟨1,one_pow _⟩

theorem modular : (ribbon P).IsModular ℂ :=
  (prime P.labels (rule P.toRealization) (ribbon P)).1

theorem rank : Nat.card (SimpleClass P.C) = 5 :=
  (Nat.card_congr P.labels.symm).trans (Nat.card_fin _)

theorem not_anisotropic : ¬ IsCompletelyAnisotropic ℂ P.C := by
  rw [completelyAnisotropic_iff_card,card_etale P.labels (rule P.toRealization)]
  decide

def entry : Nonminimal 5 := nonminimalClass (modular P) (rank P) (not_anisotropic P)

theorem entry_classification : ClassifiedBy braidedRel entry (fun _ => True) where
  equiv_iff P Q := (FusionTable.BraidedRealization.braidedSetoid_iff P Q).trans
    (nonminimalClass_eq_iff (modular P) (rank P) (not_anisotropic P)
      (modular Q) (rank Q) (not_anisotropic Q)).symm
  exists_iff x := by
    refine iff_of_true trivial ?_
    rcases x with ⟨q,bad⟩
    revert bad
    refine Quotient.inductionOn q ?_
    intro M bad
    have m : M.twist.IsModular ℂ := M.modular.modular
    obtain ⟨e,t⟩ := (nonminimal_iff m M.rank_eq).mp bad
    let R : BraidedModel := FusionTable.BraidedRealization.ofTable ℂ _ M.carrier e
      (t.trans levelFour_table.symm)
    exact ⟨R,Subtype.ext ((braidedClassOf_eq_model (modular R) (rank R) M).mpr
      ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨LinearBraidedEquivalence.refl⟩))⟩

/-- The orientation coordinate is the first of the two indices. -/
def nonminimalClasses : Nonminimal 5 ≃ (Fin 2 × Bool) :=
  entry_classification.labelsEquiv.symm.trans orientedClasses

theorem card_nonminimal : Nat.card (Nonminimal 5) = 4 := by
  rw [Nat.card_congr nonminimalClasses,Nat.card_eq_fintype_card]
  decide

theorem witt_entry (x : Quotient braidedRel) :
    (entry_classification.labelsEquiv x).val.witt = classWitt x := by
  induction x using Quotient.inductionOn with
  | _ Q =>
    rw [ClassifiedBy.labelsEquiv_mk,classWitt_mk Q (ribbon Q)]
    exact BraidedClasses.witt_braidedClassOf (modular Q) (rank Q)

theorem witt (x : Nonminimal 5) :
    x.val.witt = Three.value (nonminimalClasses x).1 := by
  have eq := witt_entry (entry_classification.labelsEquiv.symm x)
  rw [Equiv.apply_symm_apply] at eq
  exact eq

theorem card_witt_fiber (i : Fin 2) :
    Nat.card {x : Nonminimal 5 // x.val.witt = Three.value i} = 2 := by
  let E : {x : Quotient braidedRel // classWitt x = Three.value i} ≃
      {x : Nonminimal 5 // x.val.witt = Three.value i} :=
    Equiv.subtypeEquiv entry_classification.labelsEquiv (fun x => by rw [witt_entry])
  exact (Nat.card_congr E.symm).trans (card_condensation_fiber i)

end CatLib.LowRankModular.Five
