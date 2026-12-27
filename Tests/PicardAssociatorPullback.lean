/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:17:46 +08:00
-/
import CatLib.FusionCategory.Grading.PicardAssociatorPullback

/-! The restriction of a class is represented by a comparison of actual
associators. It intertwines the actions of the third cohomology groups. -/

open CategoryTheory CatLib CatLib.PicardMultiplication.CoherentReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u

variable {k G H : Type u} [Field k] [Group G] [Group H]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} (f : H →* G) (a : P.CoherentReassociation)

example (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :
    letI := a.torsor
    ∃ (b : (P.comap f).CoherentReassociation) (a' : P.CoherentReassociation)
        (b' : (P.comap f).CoherentReassociation),
      letI := b.torsor
      classOf a' = ξ +ᵥ classOf a ∧ classOf b' = scalarPullback kˣ f 3 ξ +ᵥ classOf b ∧
      Nonempty (((P.comap f).comparisons b'.val).reassociation.Comparison
        (P.comparisons a'.val).reassociation (P.comapFunctor f)) := by
  let := a.torsor
  obtain ⟨b,⟨r⟩⟩ := exists_comap f a
  let := b.torsor
  obtain ⟨a',b',r',ha,hb,_⟩ := comapClasses_realized f a b r (ξ +ᵥ classOf a)
  have t : comapClasses f a b (classOf a) = classOf b := by
    apply b.classification.injective
    rw [comapClasses,Equiv.apply_symm_apply,classification_self,classification_self,map_zero]
  rw [comapClasses_vadd,t] at hb
  exact ⟨b,a',b',ha,hb,⟨r'⟩⟩
