/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:27:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedTrace
public import CatLib.FusionCategory.Frobenius.IntegralSums

/-! # From structural lifts on marked objects to the local dimension inequality -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000



section
variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E]
    {q : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}
    (n : SourceNorm q w)

namespace IntegralPresentation
variable {Word : E → Prop} {s : WordMoves Word} {F : D ⥤ E} [F.Monoidal]
    (a : IntegralPresentation F s n.r) (r : PivotalStructure E)

structure Caps : Prop where
  cup : ∀ {X}, Word X → Liftable n a (η_ X (Xᘁ))
  eval : ∀ {X}, Word X → Liftable n a (ε_ X (Xᘁ))
  leftInv : ∀ {X}, Word X → Liftable n a (λ_ X).inv
  right : ∀ {X}, Word X → Liftable n a (ρ_ X).hom
  rightInv : ∀ {X}, Word X → Liftable n a (ρ_ X).inv
  cap : ∀ {X}, Word X → Liftable n a (pivotalCap r X)

variable [IsAlgClosed k] [F.Additive] [F.Linear k] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]

theorem coordinates (m : Caps n a r) (hs : n.HasSums) (hc : Covers n a)
    (ha : IsNonarchimedean w) (ht : HasSphericalCompleteness w) (hr : Function.Surjective w)
    {B G : E} (hn : 𝟙 B ≠ 0) (hg : Word G)
    (u : ∀ j : SimpleClass E, G ⟶ j.rep) [∀ j, Epi (u j)] :
    ∃ t : WordCoordinates (closure n a) r w, t.norm.HasWordSums ∧ t.norm.HasScalarLifts B := by
  let b := close n a
  obtain ⟨t,hb⟩ := (n.frames b ha).exists_coordinates r ha m.cup m.eval m.leftInv
    m.right m.rightInv m.cap
  exact ⟨t,wordSums n a hs hc t,t.scalarLifts_of_frame
    ((n.frames b ha).target r ha) rfl (fun _ _ => hb) ht hr hn (D := fun _ => G) (fun _ => hg) u⟩

end IntegralPresentation

end

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    {q : PivotalStructure D} {w : AbsoluteValue ℂ ℝ≥0}
    (n : SourceNorm q w)

namespace DiagonalObject.MarkedWires
open IntegralPresentation
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E} [T.tensor.obj.Monoidal]
    {P : TargetTags ℂ E} (b : MarkedWires T P) (p : PivotalStructure C)
    {F : D ⥤ P.Obj} [F.Monoidal] [F.Additive] [F.Linear ℂ]
    {s : WordMoves P.Word} (a : IntegralPresentation (k := ℂ) (Word := P.Word) F s n.r) {δ : ℂ}

theorem local_bound (hp : p.IsSpherical) (v : FinitePlace (pivotalDimensionField p))
    (hw : ∀ z : pivotalDimensionField p, (w (z : ℂ) : ℝ) = v z)
    (ht : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (hs : n.HasSums) (hc : Covers n a)
    (m : Caps n a (P.pivot (delignePivotal ℂ T p))) (hδ : δ ≠ 0)
    (h : b.Bounded p (closure n a) δ) (i : SimpleClass C) :
    v (fieldSumSquares p / simpleDimension p i) ≤ 1 := by
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ P.Obj
  obtain ⟨u,hu⟩ := TargetTags.covers T P b.gen
  let : ∀ j, Epi (u j) := hu
  have hn : 𝟙 (P.bare (obj ℂ T)) ≠ 0 := fun h => obj_nonzero T
    (((P.eval.map_id _).symm.trans (congrArg P.eval.map h)).trans (P.eval.map_zero _ _))
  obtain ⟨t,h₁,h₂⟩ := coordinates n a _ m hs hc (nonarchimedean_of_finitePlace v w hw)
    ht hr hn (P.word_mem b.gen) u
  rw [← hw,IntermediateField.coe_div,coe_fieldSumSquares]
  exact_mod_cast (b.ratio p t i).trans (b.contractive p t v hw hp hδ h h₁ h₂)

end DiagonalObject.MarkedWires
end CatLib.Frobenius
