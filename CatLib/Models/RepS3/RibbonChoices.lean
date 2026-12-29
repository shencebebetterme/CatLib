/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:14:27 +08:00
-/
module

public import CatLib.Models.RepS3.RibbonClassification

/-! # Choosing the braiding and twist on a fixed S₃ tensor category

Forgetting the twist gives a bijection on structures themselves. In the
untwisted tensor class the phase parametrizes the choices, with precisely
one symmetric braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3.Marking
open CategoryTheory RibbonStructure
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

/-- Each braiding admits exactly one compatible ribbon. -/
def forgetTwist : RibbonChoices C ≃ BraidedCategory C where
  toFun s := s.1
  invFun b := by
    let := BraidedFusionCategory.ofExisting ℂ C
    exact ⟨b,Q.ribbon⟩
  left_inv := by
    rintro ⟨b,r⟩
    let := BraidedFusionCategory.ofExisting ℂ C
    exact congrArg (Sigma.mk b) (Q.subsingleton_ribbon.elim Q.ribbon r)
  right_inv _ := rfl

def ribbonChoices (u : Q.parameter = trivial) : RibbonChoices C ≃ Phase :=
  Q.forgetTwist.trans (Q.braidings u)

theorem ribbonChoices_eq_iff (u : Q.parameter = trivial) (s : RibbonChoices C) (z : Phase) :
    Q.ribbonChoices u s = z ↔ letI := s.1; EquivalentOver ℂ s.2 (modelRibbon z) := by
  let := s.1
  let := BraidedFusionCategory.ofExisting ℂ C
  exact (Q.ribbon_iff s.2 z).symm

theorem existsUnique_ribbonChoice (u : Q.parameter = trivial) (z : Phase) :
    ∃! s : RibbonChoices C, letI := s.1; EquivalentOver ℂ s.2 (modelRibbon z) :=
  ⟨_,(Q.ribbonChoices_eq_iff u _ z).mp ((Q.ribbonChoices u).apply_symm_apply z),
    fun s h => (Q.ribbonChoices u).eq_symm_apply.mpr ((Q.ribbonChoices_eq_iff u s z).mpr h)⟩

theorem existsUnique_symmetric (u : Q.parameter = trivial) :
    ∃! b : BraidedCategory C, letI := b; ∀ X Y : C, Centralizes X Y := by
  have f (b : BraidedCategory C) : (∀ X Y : C, Centralizes X Y) ↔ Q.braidings u b = trivial :=
    Q.symmetric_iff
  exact ⟨_,(f _).mpr ((Q.braidings u).apply_symm_apply trivial),
    fun b h => (Q.braidings u).eq_symm_apply.mpr ((f b).mp h)⟩

theorem card_ribbonChoices :
    Nat.card (RibbonChoices C) = if Q.parameter = trivial then 3 else 0 :=
  (Nat.card_congr Q.forgetTwist).trans Q.card_braidings

end CatLib.RepS3.Marking
