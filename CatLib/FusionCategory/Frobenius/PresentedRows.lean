/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:32:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PullFrames
public import CatLib.FusionCategory.Frobenius.PresentationEstimate

/-! # Clearing the diagonal rows using only the chosen presentations

The trace defect of the word lattice gives the clearing scalar δ
directly. No choice of a smaller element of the valued field is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type 1} [Category.{0} C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]
    {D : Type 1} [Category.{0} D] [FusionCategory k D]
    {p : PivotalStructure C} {q : PivotalStructure D}
    {w : AbsoluteValue k ℝ≥0} {δ : k} {d : FusionTree I × FusionTree I → ℕ}
    {a : Lattice k L d} {ar : S → Arrow L}

namespace SumFrame
variable (F : D ⥤ C) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (x : ∀ X, SumFrame L (F.obj X))
    (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)
    (ht : ∀ {X} (f : X ⟶ X), comparisonTrace k p.iso (F.obj X) (F.map f) =
      comparisonTrace k q.iso X f)

include h hw in
theorem frames_of_dimensions [IsAlgClosed k] [Fintype (SimpleClass D)]
    (hd : ∀ (X : D) [Simple X], pivotalDimension k p (F.obj X) = pivotalDimension k q X) :
    ∃ t : ∀ X : D, BlockFrame SimpleClass.rep X,
      (∀ X i, pull F x a w ((t X).ι i) ≤ 1) ∧
      ∀ X i, pull F x a w ((t X).π i) ≤ (w δ)⁻¹ := by
  apply pull_frames F x h hw (q := q)
  intro X f
  exact comparisonTrace_map_of_simple_dimensions k q p F hd f

end SumFrame
end CatLib.Frobenius.FusionTree

namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionTree NumberField Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {Word : E → Prop} (s : WordMoves Word) {w : AbsoluteValue ℂ ℝ≥0}
    (p : PivotalStructure C) {Allowed : Center C → Prop}

variable {D : Type 1} [Category.{0} D] [FusionCategory ℂ D]
    {I S : Type} {L : I → D} {q : PivotalStructure D} {δ : ℂ}
    {ar : S → Arrow L} {d : FusionTree I × FusionTree I → ℕ} {a : Lattice ℂ L d}
    (F : Center C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]
    (x : ∀ A, SumFrame L (F.obj A))

def PairLift (Allowed : Center C → Prop) (a : Lattice ℂ L d) (w : AbsoluteValue ℂ ℝ≥0) :=
  ∀ {A B : Center C}, Allowed A → Allowed B → ∀ (b : B ⟶ A) (u : A ⟶ B),
    SumFrame.pull F x a w b ≤ 1 → SumFrame.pull F x a w u ≤ 1 →
      s.good (T.tensor.obj.map (b.fᘁ ×ₘ u.f.mop))

omit [T.tensor.obj.Monoidal] in
theorem cleared_of_word_lattice (hw : IsNonarchimedean w) (ha : WordLattice q δ ar w a)
    (hd : ∀ (X : Center C) [Simple X],
      pivotalDimension ℂ q (F.obj X) = pivotalDimension ℂ (centerPivotal p) X)
    (simple : ∀ j : SimpleClass (Center C), Allowed j.rep)
    (lift : PairLift T s F x Allowed a w) :
    ClearedRows ℂ T s Allowed δ := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨t,hc,hr⟩ := SumFrame.frames_of_dimensions (p := q) (q := centerPivotal p) F x ha hw hd
  exact rows_of_frame ℂ T s δ (fun {_ _} f => SumFrame.pull F x a w f) w (w δ)⁻¹
    (by by_cases he : w δ = 0 <;> simp [he]) (SumFrame.pull_scalar F x a w) simple lift t hc hr

end CatLib.Frobenius.DiagonalObject
