/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:06:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkPresentation

/-! # Integral lifts can be tested on a family of marked summands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    {q : PivotalStructure D} {w : AbsoluteValue ℂ ℝ≥0}
attribute [local instance] Abelian.hasFiniteBiproducts
open MonoidalPreadditive

def SourceNorm.UnitSums (n : SourceNorm q w) : Prop :=
  ∀ {A B : D} {m : ℕ} (f : Fin m → (A ⟶ B)), (∀ i, n.r (f i) ≤ 1) → n.r (∑ i, f i) ≤ 1

variable {I : Type} {L : I → E} {A : E}

def BlockFrame.sumIso (a : BlockFrame L A) : (⨁ fun i => L (a.label i)) ≅ A where
  hom := biproduct.desc a.ι
  inv := biproduct.lift a.π
  hom_inv_id := by
    apply biproduct.hom_ext
    intro i
    apply biproduct.hom_ext'
    intro j
    rw [Category.assoc (biproduct.desc a.ι),biproduct.ι_desc_assoc,biproduct.lift_π,Category.id_comp]
    by_cases h : j = i
    · subst j; rw [a.diag,biproduct.ι_π_self]
    · rw [a.off _ _ h,biproduct.ι_π_ne _ h]
  inv_hom_id := by rw [biproduct.lift_desc]; exact a.total

namespace SourceMark

variable {F : D ⥤ E} [F.Monoidal] {X Y Z W : E}
    (n : SourceNorm q w)
variable (z : ∀ i, SourceMark F (L i))

def Covers : Prop := ∀ {X} (x : SourceMark F X), ∃ a : BlockFrame L X,
  (∀ i, Good n (z (a.label i)) x (a.ι i)) ∧ ∀ i, Good n x (z (a.label i)) (a.π i)

variable {n} [F.Additive] (hs : n.UnitSums) {x : SourceMark F X} {y : SourceMark F Y}
    {t : SourceMark F Z}

include hs
omit [F.Monoidal] in
theorem sum {m : ℕ} (f : Fin m → (X ⟶ Y)) (h : ∀ i, Good n x y (f i)) :
    Good n x y (∑ i, f i) := by
  choose g hg e using h
  refine ⟨∑ i, g i,hs g hg,?_⟩
  rw [F.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => e i

theorem test_left (a : BlockFrame L Y) (hp : ∀ i, Good n y (z (a.label i)) (a.π i))
    {f : X ⊗ Y ⟶ Z}
    (h : ∀ i, Good n (x.tensor (z (a.label i))) t (X ◁ a.ι i ≫ f)) :
    Good n (x.tensor y) t f := by
  have e := sum hs _ (fun i => ((hp i).left x).thenGood (h i))
  simp only [← Category.assoc,← whiskerLeft_comp,← Preadditive.sum_comp,← whiskerLeft_sum,
    a.total,whiskerLeft_id,Category.id_comp] at e
  exact e

theorem test_right (a : BlockFrame L X) (hp : ∀ i, Good n x (z (a.label i)) (a.π i))
    {f : X ⊗ Y ⟶ Z}
    (h : ∀ i, Good n ((z (a.label i)).tensor y) t (a.ι i ▷ Y ≫ f)) :
    Good n (x.tensor y) t f := by
  have e := sum hs _ (fun i => ((hp i).right y).thenGood (h i))
  simp only [← Category.assoc,← comp_whiskerRight,← Preadditive.sum_comp,← sum_whiskerRight,
    a.total,id_whiskerRight,Category.id_comp] at e
  exact e

end SourceMark
end CatLib.Frobenius
