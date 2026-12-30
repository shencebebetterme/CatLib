/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:20:30 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Splitting
public import CatLib.CategoryTheory.Linear.ScaleIso

/-! # Normalizing passage across the invertible line

There is a one-dimensional space of maps from the generator to its
product with two copies of the line. The two crossing paths differ by
a nonzero scalar. Rescale passage by a square root of this scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
open CategoryTheory Category MonoidalCategory TensorRightComparison Transition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}

namespace Splitting
variable (S : Splitting A Y)
local notation "U" => atom A
local notation "V" => atom Y
local notation "J" => S.diagram
local notation "F" => tensorRight A
local notation "G" => tensorRight Y

/-- The line-square relation up to its initial scalar. -/
def Compatible (t : ℂ) : Prop :=
  G ◁ₜ (J).line.hom = t • ((J).line.hom ▷ₜ G ≫ F ◁ₜ (J).pass.hom ≫ (J).pass.hom ▷ₜ F)

def scalePass (c : ℂˣ) : Splitting A Y := { S with pass := scaleIsoByUnit c S.pass }

theorem scalePass_hom (c : ℂˣ) : (S.scalePass c).diagram.pass.hom = (c : ℂ) • (J).pass.hom :=
  TensorRightComparison.smul _ _ _ _

theorem scalePass_balanced (c : ℂˣ) (h : S.Compatible ((c : ℂ)^2)) :
    (S.scalePass c).diagram.Balanced := by
  unfold Diagram.Balanced
  rw [scalePass_hom,Functor.whiskerLeft_smul,Functor.whiskerRight_smul,
    Linear.smul_comp,Linear.comp_smul,Linear.comp_smul,Linear.comp_smul,smul_smul,← sq]
  exact h

theorem preserve_balance (c : ℂˣ) (h : S.diagram.Balanced) (e : (c : ℂ)^2 = 1) :
    (S.scalePass c).diagram.Balanced := by
  apply S.scalePass_balanced
  rw [e]
  unfold Compatible
  rw [one_smul]
  exact h

theorem ratio [Simple Y] : ∃ t, S.Compatible t ∧ t ≠ 0 := by
  have u : Module.finrank ℂ (Y ⟶ Y ⊗ (A ⊗ A)) = 1 := by
    let e : Y ≅ Y ⊗ (A ⊗ A) := (ρ_ Y).symm ≪≫ whiskerLeftIso Y S.line
    rw [← (Linear.homCongr ℂ (Iso.refl Y) e).finrank_eq]
    exact finrank_endomorphism_simple_eq_one ℂ Y
  have x : IsMap V (prod V (prod U U)) ((J).aa.inc generator ((),())) :=
    (S.a_translated.mul S.a_translated).inc generator ((),())
  have d : (J).aa.inc generator ((),()) ≠ 0 := by
    intro n
    have f := (J).aa.exact generator ((),()) rfl
    rw [n,Limits.zero_comp] at f
    exact identity_ne_zero V (id_nonzero Y) f.symm
  have v := (S.line_hom.left V).rebracket (IsMap.unit_right_inv V)
  obtain ⟨t,e⟩ := IsMap.line u x d v
  refine ⟨t,?_,?_⟩
  · unfold Compatible
    refine e.trans (congrArg (t • ·) ?_)
    exact assoc _ _ _
  intro n
  rw [n,zero_smul] at e
  have a : G ◁ₜ (J).line.hom ≫ G ◁ₜ (J).line.inv = 𝟙 G := by
    rw [← Functor.whiskerLeft_comp,Iso.hom_inv_id]
    rfl
  rw [e,Limits.zero_comp] at a
  exact identity_ne_zero V (id_nonzero Y) a.symm

include S in
theorem normalize [Simple Y] : ∃ T : Splitting A Y, T.diagram.Balanced := by
  obtain ⟨t,d,n⟩ := S.ratio
  obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  have e : c ≠ 0 := fun z => n (by rw [z,zero_pow two_ne_zero])
  exact ⟨_,S.scalePass_balanced (Units.mk0 c e) d⟩

end Splitting
end CatLib.RankFour.TwoDTwo
