/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:02:02 +08:00
-/
module

public import CatLib.Classification.Pointed.Third
public import CatLib.FusionCategory.Pointed.TensorEquivalence
public import CatLib.FusionCategory.Pointed.GroupRule
public import CatLib.Classification.Modular.Pointed.Models
import CatLib.TensorCategory.SimpleGroup.Properties

/-! # Pointed fusion categories of ranks two through five

We classify arbitrary pointed fusion categories up to complex linear tensor
equivalence, without requiring braidings, pivotal structures or fiber functors.
The group and associator of every representative are explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

open CategoryTheory TensorCategory PointedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- An automorphism orbit of ordinary associators on a group of the list. -/
abbrev TensorLabel := Σ s : Shape, Fin s.tensorCount

namespace TensorLabel

def rank (a : TensorLabel) : ℕ := a.1.rank

/-- Twisted graded vector spaces, with the normalized cocycle of the row. -/
abbrev Model (a : TensorLabel) :=
  TwistedGradedVec _ (a.1.law (a.1.tensorRow a.2))

abbrev line (a : TensorLabel) : a.1.G → a.Model := GradedVec.line ℂ

theorem groupOfSimples (a : TensorLabel) : IsGroupOfSimples a.line :=
  TwistedGradedVec.line_groupOfSimples _

theorem rank_model (a : TensorLabel) : Nat.card (SimpleClass a.Model) = a.rank :=
  (Nat.card_congr a.groupOfSimples.labels.symm).trans a.1.card

/-- The tensor models are pairwise inequivalent, including the models
with different simple groups of the same cardinality. -/
theorem tensor_iff_eq (a b : TensorLabel) :
    IsTensorEquivalent ℂ a.Model b.Model ↔ a = b := by
  rw [TwistedGradedVec.isTensorEquivalent_iff]
  constructor
  · obtain ⟨s,i⟩ := a
    obtain ⟨t,j⟩ := b
    rintro ⟨e,h⟩
    have he := Shape.eq_of_equiv (s := s) (t := t) e
    subst t
    exact congrArg (Sigma.mk s) (s.third_unique (i := i) (j := j) e h)
  · rintro rfl
    exact ⟨MulEquiv.refl _,rfl⟩

theorem unique {C : Type*} [Category* C] [FusionCategory ℂ C] {a b : TensorLabel}
    (ha : IsTensorEquivalent ℂ a.Model C) (hb : IsTensorEquivalent ℂ b.Model C) :
    a = b :=
  (a.tensor_iff_eq b).mp (ha.trans hb.symm)

end TensorLabel

/-- With a fixed simple group, the rows run through all tensor classes. -/
theorem Shape.tensor_classification (s : Shape) {C : Type*} [Category* C] [FusionCategory ℂ C]
    {x : s.G → C} (hx : IsGroupOfSimples x) :
    ∃! i : Fin s.tensorCount, IsTensorEquivalent ℂ (TensorLabel.Model ⟨s,i⟩) C := by
  obtain ⟨ω,h,F,m,a,l,e,_⟩ := hx.gradedEquivalence ℂ
  obtain ⟨i,σ,hs⟩ := s.third_exhaustive h
  have E : IsTensorEquivalent ℂ (TensorLabel.Model ⟨s,i⟩) C :=
    ((TwistedGradedVec.isTensorEquivalent_iff h (s.law (s.tensorRow i))).mpr
      ⟨σ,hs⟩).symm.trans ⟨F,m,IsFaithfulExactLinear.of_isEquivalence _,e⟩
  exact ⟨i,E,fun j E' => eq_of_heq (Sigma.mk.inj (TensorLabel.unique E' E)).2⟩

/-- Every complex pointed fusion category of rank two through five is
tensor equivalent to exactly one of the sixteen graded models. -/
theorem tensor_classification (C : Type*) [Category* C] [PointedFusionCategory ℂ C]
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5) :
    ∃! a : TensorLabel, IsTensorEquivalent ℂ a.Model C := by
  let := finiteUnits ℂ C
  rw [← card_units C] at lo hi
  obtain ⟨s,⟨e⟩⟩ := Shape.exists_equiv (Skeleton C)ˣ lo hi
  obtain ⟨i,h,_⟩ := s.tensor_classification ((units_groupOfSimples ℂ C).comp_mulEquiv e)
  exact ⟨⟨s,i⟩,h,fun _ h' => TensorLabel.unique h' h⟩

end CatLib.LowRankPointed
