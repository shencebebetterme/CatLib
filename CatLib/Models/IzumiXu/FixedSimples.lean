/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:43:04 +08:00
-/
module

public import CatLib.Models.IzumiXu.Reflection
public import CatLib.FusionCategory.FusionMultiplicity.FixedLine
public import CatLib.TensorCategory.Equivariantization.InductionProducts
public import CatLib.TensorCategory.Equivariantization.InductionGram
public import CatLib.TensorCategory.Equivariantization.InductionSimple
public import CatLib.FusionCategory.Dimension.Numbering

/-! # The five simple objects of the reflection equivariantization

The vacuum and the noninvertible line carry two linearizations each.
The remaining two invertible lines form one free orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Reflection
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject FusionMultiplicity
open CatLib.CyclicTwo (Two)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000


abbrev Base := Category .six
abbrev L (a : Label) : Base := GradedVec.line ℂ a

instance simple_line (a : Label) : Simple (L a) := GradedVec.simple_line ℂ a

theorem line_injective {a b : Label} (h : Nonempty (L a ≅ L b)) : a = b :=
  (labels .six).injective (SimpleClass.of_eq_iff.mpr h)

theorem card_two : Fintype.card Two = 2 := by decide +kernel

def free : Fixed := (induction Two Base).obj (L 1)

def flipIso : L 2 ≅ (act Base CyclicTwo.flip).obj (L 1) :=
  (symmetry.relabel CyclicTwo.flip).lineIso 2 1 rfl

instance simple_free : Simple free := by
  apply simple_induction_of_moves ℂ
  intro g hg
  rcases CyclicTwo.cases g with rfl | rfl
  · rfl
  · exact absurd (line_injective ⟨flipIso ≪≫ hg.some⟩) (by decide)

def label (i : Fin 5) : Label := if i.val ≤ 1 then 0 else 3
def negative (i : Fin 5) : Bool := decide (i = 1 ∨ i = 4)
def weight (i : Fin 5) : Two →* ℂ :=
  if negative i then CyclicTwo.sign ℂ else 1

theorem stable (i : Fin 5) (g : Two) : (symmetry.relabel g).equiv (label i) = label i := by
  rcases CyclicTwo.cases g with rfl | rfl
  · rfl
  · unfold label; split <;> rfl

def lift (i : Fin 5) : Fixed := symmetry.fixedLine (stable i) (weight i)

instance simple_lift (i : Fin 5) : Simple (lift i) := by
  let : Simple ((EquivariantObject.forget Two Base).obj (lift i)) := simple_line _
  exact (EquivariantObject.forget Two Base).simple_of_simple_obj _

def model (i : Fin 5) : Fixed := if i = 2 then free else lift i

instance simple_model (i : Fin 5) : Simple (model i) := by
  unfold model
  split <;> infer_instance

theorem line_fp (a : Label) : fusionFPDim ℂ (L a) = dimension .six a :=
  (fusionFPDim_iso ℂ (SimpleClass.repOfIso (L a))).symm.trans (fp .six _)

theorem free_fp : fusionFPDim ℂ free = 2 := by
  rw [free,fpDim_induction ℂ,card_two,line_fp]
  norm_num [dimension]

theorem lift_fp (i : Fin 5) : fusionFPDim ℂ (lift i) = dimension .six (label i) :=
  (fpDim_forget ℂ _).symm.trans (line_fp _)


def classOf (i : Fin 5) : SimpleClass Fixed := SimpleClass.of (model i)

theorem squares :
    ∑ i, fusionFPDim ℂ (classOf i).rep ^ 2 = fusionGlobalFPDim (C := Fixed) ℂ := by
  let := SimpleClass.fintype ℂ Base
  have m (i : Fin 5) : fusionFPDim ℂ (classOf i).rep =
      if i = 2 then 2 else dimension .six (label i) := by
    rw [classOf,fusionFPDim_iso ℂ (SimpleClass.repOfIso _),model]
    split
    · exact free_fp
    · exact lift_fp _
  rw [globalFPDim ℂ Two Base,card_two,fusionGlobalFPDim_eq_sum,
    ← (labels .six).sum_comp]
  simp_rw [m, fp]
  norm_num [Fin.sum_univ_four,Fin.sum_univ_succ,label,dimension]
  ring

end CatLib.IzumiXu.Reflection
