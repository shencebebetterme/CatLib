/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:35:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PresentedRows
public import CatLib.FusionCategory.Frobenius.DiagonalWords

/-! # From a lattice and compatible lifts to the exceptional estimates -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter FusionTree NumberField Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type 1} [Category.{0} C]
    [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (p : PivotalStructure C) {w : AbsoluteValue ℂ ℝ≥0}

variable {D : Type 1} [Category.{0} D] [FusionCategory ℂ D]
    {I S : Type} {L : I → D} {q : PivotalStructure D} {δ : ℂ}
    {ar : S → Arrow L} {d : FusionTree I × FusionTree I → ℕ} {a : Lattice ℂ L d}
    (F : Center C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]
    (x : ∀ A, SumFrame L (F.obj A))

/-- Compatibility required at a single valued extension. The frames are
allowed to depend on the word lattice. -/
def HasTransfer (a : Lattice ℂ L d) (w : AbsoluteValue ℂ ℝ≥0) : Prop :=
  ∃ (E : Type 1) (_ : Category.{0} E) (_ : FusionCategory ℂ E) (_ : Fintype (SimpleClass E))
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) (_ : T.tensor.obj.Monoidal)
    (Word : E → Prop) (s : WordMoves Word) (Allowed : Center C → Prop),
    DiagonalWords T s p Allowed ∧ PairLift T s F x Allowed a w ∧
    StructuralMoves s (delignePivotal ℂ T p) ∧ HasIntegralPresentation w s

variable (hp : p.IsSpherical) (hδ : δ ≠ 0)
    (hd : ∀ (X : Center C) [Simple X],
      pivotalDimension ℂ q (F.obj X) = pivotalDimension ℂ (centerPivotal p) X)

include hp hδ hd

theorem HasTransfer.contractive
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ z : K, (w (z : ℂ) : ℝ) = v z)
    (hn : IsNonarchimedean w) (hs : HasSphericalCompleteness w) (hu : Function.Surjective w)
    (ha : WordLattice q δ ar w a) (ht : HasTransfer p F x a w) :
    HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w := by
  obtain ⟨E,_,_,_,T,_,Word,s,Allowed,b,lift,m,src⟩ := ht
  have rows := cleared_of_word_lattice T s p F x hn ha hd b.simple lift
  exact DiagonalWords.contractive T p v hw b hδ rows hp m src hs hu

theorem exceptional_of_lattices
    (ha : ∀ v ∈ exceptionalPlaces p, ∃ w : AbsoluteValue ℂ ℝ≥0,
      (∀ z : pivotalDimensionField p, (w (z : ℂ) : ℝ) = v z) ∧
      IsNonarchimedean w ∧ HasSphericalCompleteness w ∧ Function.Surjective w ∧
      ∃ (d : FusionTree I × FusionTree I → ℕ) (a : Lattice ℂ L d),
        WordLattice q δ ar w a ∧ ∃ x : ∀ X, SumFrame L (F.obj X), HasTransfer p F x a w) :
    ExceptionalTraceEstimates p := by
  intro v hv
  obtain ⟨w,hw,hn,hs,hu,d,a,h,x,t⟩ := ha v hv
  exact ⟨w,hw,HasTransfer.contractive p F x hp hδ hd v hw hn hs hu h t⟩

end CatLib.Frobenius.DiagonalObject
