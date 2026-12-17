/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:15:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkDualSum
public import CatLib.FusionCategory.Frobenius.PartialTrace

/-! # The three required duality maps can be checked on a covering family -/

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
open MonoidalPreadditive FusionTree
variable {I : Type} {L : I → E}
namespace SourceMark
variable {F : D ⥤ E} [F.Monoidal] {X Y : E} (n : SourceNorm q w)
    (p : PivotalStructure E)

structure DualMaps (x : SourceMark F X) (y : SourceMark F (Xᘁ : E)) : Prop where
  cup : Good n (one F) (x.tensor y) (η_ X (Xᘁ))
  eval : Good n (y.tensor x) (one F) (ε_ X (Xᘁ))
  cap : Good n (x.tensor y) (one F) (pivotalCap p X)

theorem expand_cup (a : BlockFrame L X) :
    η_ X (Xᘁ) = ∑ i, η_ (L (a.label i)) ((L (a.label i))ᘁ) ≫ (a.ι i ⊗ₘ (a.π i)ᘁ) := by
  simp only [MonoidalCategory.tensorHom_def',coevaluation_comp_rightAdjointMate_assoc,
    ← comp_whiskerRight,← Preadditive.comp_sum,← sum_whiskerRight,a.total,
    id_whiskerRight,Category.comp_id]

variable {n p} [F.Additive] (hs : n.UnitSums) (t : n.HasSums)
    {z : ∀ i, SourceMark F (L i)} (hc : Covers n z)
    (h : ∀ i, ∃ y, DualMaps n p (z i) y)
include hs t hc h

theorem dual_maps (x : SourceMark F X) : ∃ y, DualMaps n p x y := by
  obtain ⟨a,hi,hp⟩ := hc x
  choose u hu using h
  obtain ⟨y,hy,hq⟩ := realize_sum a.dualFrame t u
  refine ⟨y,?_,?_,?_⟩
  · rw [expand_cup a]
    apply sum hs
    exact fun i => (hu (a.label i)).cup.thenGood (prod n (hi i) (hy i))
  · apply test_left z hs a hp
    intro i
    rw [← rightAdjointMate_comp_evaluation]
    exact ((hq i).right _).thenGood (hu (a.label i)).eval
  · apply test_right z hs a hp
    intro i
    rw [← pivotalCap_dinatural]
    exact ((hq i).left _).thenGood (hu (a.label i)).cap

theorem duality_of_blocks : ∃ d : Dual F, Cups n d ∧ Pivotal n d p := by
  let d : Dual F := fun {_} x => (dual_maps hs t hc h x).choose
  have e {X} (x : SourceMark F X) : DualMaps n p x (d x) := (dual_maps hs t hc h x).choose_spec
  exact ⟨d,⟨fun x => (e x).cup,fun x => (e x).eval⟩,fun x => (e x).cap⟩

end SourceMark
end CatLib.Frobenius
