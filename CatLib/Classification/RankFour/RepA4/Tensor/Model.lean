/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:30:22 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Associator
public import CatLib.Classification.RankFour.RepA4.Table
public import CatLib.Models.GradedVec.Twist.ReindexAction
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.FusionCategory.Pointed.GroupRule
public import CatLib.TensorCategory.Equivariantization.Dimension
import CatLib.FusionCategory.Dimension.MoritaIntegrality
import CatLib.FusionCategory.Pointed.Rank
import CatLib.TensorCategory.Equivariantization.InductionSimple

/-! # Two tensor models of the representation rule of A₄

The orbit of a nontrivial line is free. Its induction is the unique
noninvertible simple object of the resulting fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
namespace Triality
open EquivariantObject
attribute [local instance] Abelian.hasFiniteBiproducts

variable (i : ZMod 2)

/-- The two twisted pointed categories with a permutation of order three. -/
abbrev Plane := TwistedGradedVec (associator i) (law i)

abbrev line : Klein → Plane i := GradedVec.line ℂ

theorem lines : IsGroupOfSimples (line i) := TwistedGradedVec.line_groupOfSimples (law i)

instance (a : Klein) : Simple (line i a) := (lines i).simple a

instance : CategoricalGroupAction Three (Plane i) :=
  TwistedGradedVec.Permutation.action (law i) rotate

instance : TensorGroupAction ℂ Three (Plane i) :=
  TwistedGradedVec.Permutation.tensor (law i) rotate (invariant i)

theorem act_line (g : Three) (a : Klein) :
    Nonempty ((act (Plane i) g).obj (line i a) ≅ line i (rotate g a)) :=
  TwistedGradedVec.Permutation.act_line (law i) rotate g a

/-- Equivariantization for the specified invariant cocycle. -/
abbrev Model := EquivariantObject Three (Plane i)

abbrev triplet : Model i := (induction Three (Plane i)).obj (line i Klein.x)

instance : Simple (triplet i) := by
  apply simple_induction_of_free ℂ Three (line i Klein.x)
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨e⟩ := (mem_simpleStabilizer_iff Three (line i Klein.x) g).mp hg
  exact rotate_free g Klein.x (by decide +kernel)
    ((lines i).eq_of_iso ((act_line i g Klein.x).some.symm ≪≫ e))

theorem model_table :
    ∃ e : Fin 4 ≃ SimpleClass (Model i), categoryTable ℂ e = RankFour.Model.repA4.table ∧
      e 1 = SimpleClass.of (triplet i) := by
  refine exists_labels ?_ ?_ (SimpleClass.of (triplet i)) ?_
  · let := SimpleClass.fintype ℂ (Plane i)
    rw [EquivariantObject.globalFPDim ℂ Three (Plane i),card_three,
      (pointed_iff_globalFPDim_eq_rank ℂ).mp (lines i).isPointed,
      ← Nat.card_eq_fintype_card,← Nat.card_congr (lines i).labels,
      show Nat.card Klein = 4 from Shape.kleinFour.card]
    norm_num
  · intro X
    rw [← fpDim_forget]
    exact integral_of_pointed ℂ (lines i).isPointed _
  · rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _),triplet,
      fpDim_induction ℂ Three,card_three,
      ← fusionFPDim_iso ℂ (SimpleClass.repOfIso (line i Klein.x)),
      fusionFPDim_rep_of_invertible ℂ _ ((lines i).isPointed _ inferInstance)]
    norm_num

def labels := (model_table i).choose

theorem table : categoryTable ℂ (labels i) = RankFour.Model.repA4.table :=
  (model_table i).choose_spec.1

theorem labels_one : labels i 1 = SimpleClass.of (triplet i) :=
  (model_table i).choose_spec.2

end Triality
end CatLib.RankFour.RepA4
