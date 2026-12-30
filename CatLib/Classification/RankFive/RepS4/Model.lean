/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:33:46 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.Action
public import CatLib.Classification.RankFive.RepS4.Induction
public import CatLib.Classification.RankFive.Integral.RepresentationRows
public import CatLib.TensorCategory.Equivariantization.Nonlinear
import CatLib.TensorCategory.SimpleGroup.Laws

/-! # Realizing the symmetric-group rule at both twists

The three nonunit lines form one orbit with stabilizer of order two.
Together with the three columns at the unit, the two channels of this
orbit give rank five and total dimension twenty-four.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
open RankFour.RepA4
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
open CategoricalGroupAction EquivariantObject

theorem card : Fintype.card Triangle = 6 := Nat.card_eq_fintype_card.symm.trans order

theorem noncomm : ¬ IsMulCommutative Triangle :=
  fun h => (by decide +kernel : turn * mirror ≠ mirror * turn)
    (isMulCommutative_iff.mp h _ _)

private theorem stabilizer :
    (∑ g : Triangle, if Klein.x = move g Klein.x then (1 : ℕ) else 0) = 2 := by
  decide +kernel

theorem rank (b : Bool) : Nat.card (SimpleClass (Model b)) = 5 := by
  let K := symmetry b
  let v := cocycle b
  let := K.lift.action
  let := K.lift.tensor
  let D := RibbonModel v
  let e := RibbonModel.labels v
  let d (a : Klein) : (e a).rep ≅ RibbonModel.line v a := SimpleClass.repOfIso _
  have unit : e 1 = fusionUnitClass ℂ := SimpleClass.eq_of_nonempty_rep_iso
    ⟨d 1 ≪≫ ((line_groupOfSimples v).unit_iso (FusionCategory.simpleUnit ℂ)).some ≪≫
      (fusionUnitClassRepIso ℂ).symm⟩
  refine rank_of_two_orbits_six (C := D) card (e Klein.x)
    (fun h => (by decide +kernel : Klein.x ≠ 1) (e.injective (h.trans unit.symm)))
    (repeated_unit_of_noncomm _ D noncomm) (fun g => e (move g Klein.x)) ?_ ?_ ?_
  · intro g
    exact ⟨(act D g).mapIso (d Klein.x) ≪≫ (K.acts g Klein.x).some ≪≫ (d _).symm⟩
  · simpa only [Equiv.apply_eq_iff_eq] using stabilizer
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    rcases (by decide +kernel : ∀ a : Klein, a = 1 ∨ ∃ g : Triangle, a = move g Klein.x) a with
      rfl|⟨g,rfl⟩
    · exact Or.inl unit
    · exact Or.inr ⟨g,rfl⟩

attribute [local instance] BraidedFusionCategory.ofExisting
open FusionTable

theorem model_table (b : Bool) :
    ∃ e : Fin 5 ≃ SimpleClass (Model b), categoryTable ℂ e = RankFive.table .repS4 := by
  apply IntegralRule.numbering (rank b) (symmetry b).model_integral .repS4
  rw [(symmetry b).model_dimension,card,show Nat.card Klein = 4 from Shape.kleinFour.card]
  norm_num [IntegralRule.order]

def realization (b : Bool) : RibbonRealization.{1,0} ℂ (table_laws .repS4) :=
  .ofTable ℂ _ _ (model_table b).choose (model_table b).choose_spec (symmetry b).ribbon

theorem model_separated (s t : Bool)
    (h : Nonempty (LinearBraidedEquivalence ℂ (Model s) (Model t))) : s = t := by
  have distinct (E : LinearBraidedEquivalence ℂ (Model true) (Model false)) : False := by
    obtain ⟨a,ha⟩ := (symmetry true).maps_spin (symmetry false) E Klein.x
    norm_num [RankFour.RepA4.diagonal,BoolSign.sign,show Klein.x ≠ 1 by decide] at ha
  cases s <;> cases t
  · rfl
  · exact (distinct h.some.symm).elim
  · exact (distinct h.some).elim
  · rfl

end CatLib.RankFive.RepS4
