/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:36:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkPresentation

/-! # A local inequality from lifts in the original source category -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open NumberField MonoidalOpposite DiagonalObject
open scoped CategoryTheory.Prod
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    {q : PivotalStructure D} {w : AbsoluteValue ℂ ℝ≥0}

namespace SourceMark
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (F : D ⥤ E) (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)

def start (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    Center C := ((centralGenerator C)ᘁ : Center C) ⊗ centralGenerator C

structure Wiring where
  term : ∀ i, SourceMark F (pair ℂ T (power (start C) i).1)
  simple : ∀ j : SimpleClass (Center C), SourceMark F (pair ℂ T j.rep.1)
  gen : SourceMark F (generatorPair T)
  left : SourceMark F (T.tensor.obj.obj ((centralGenerator C).1,mop (𝟙_ C)))
  right : SourceMark F (T.tensor.obj.obj (𝟙_ C,mop (centralGenerator C).1))

namespace Wiring
variable {T F} [T.tensor.obj.Monoidal] [F.Monoidal]
    (n : SourceNorm q w) (p : PivotalStructure C) (a : Wiring F T)
local notation "V" => centralGenerator C

def Steps : Prop :=
  ∀ i, Good n ((a.term 0).tensor (a.term i)) (a.term (i+1))
    (DiagonalObject.join ℂ T (start C).1 (power (start C) i).1)

def Rows (δ : ℂ) : Prop :=
  ∀ i, ∃ r : BlockFrame SimpleClass.rep (power (start C) i), ∀ j,
    Good n (a.term i) (a.simple (r.label j))
      (δ • T.tensor.obj.map (rightAdjointMate (r.ι j).f ×ₘ (r.π j).f.mop))

structure Ends : Prop where
  enter : Good n a.gen (a.left.tensor ((a.term 0).tensor a.right)) (entrance ℂ T p (V).1)
  exit : Good n (a.left.tensor ((one F).tensor a.right)) a.gen (exitWire ℂ T (V).1)

variable (d : Dual F) (c : Coherent n) (h : Cups n d) (b : Central n F) {δ : ℂ}

def wires : MarkedWires T (tags d) where
  powers := ⟨a.term,a.simple⟩
  gen := a.gen
  left := a.left
  right := a.right

theorem bounded (hs : a.Steps n) (hr : a.Rows n δ) (he : a.Ends n p) :
    (a.wires d).Bounded p (IntegralPresentation.closure n (presentation n d c h b)) δ where
  iterates := {
    join := fun i => (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (hs i))
    rows := by
      intro i
      obtain ⟨r,hg⟩ := hr i
      exact ⟨r,fun j => (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (hg j))⟩ }
  enter := (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr he.enter)
  exit := (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr he.exit)

variable [F.Additive] [F.Linear ℂ]

include c h b in
theorem local_bound (hp : p.IsSpherical) (v : FinitePlace (pivotalDimensionField p))
    (hw : ∀ z : pivotalDimensionField p, (w (z : ℂ) : ℝ) = v z)
    (ht : HasSphericalCompleteness w) (hu : Function.Surjective w)
    (hs : n.HasSums) (hv : Pivotal n d (delignePivotal ℂ T p))
    (hz : δ ≠ 0) (hj : a.Steps n) (hr : a.Rows n δ) (he : a.Ends n p)
    (i : SimpleClass C) : v (fieldSumSquares p / simpleDimension p i) ≤ 1 :=
  (a.wires d).local_bound n p (presentation n d c h b) hp v hw ht hu hs
    (covers n d c h b) (caps n d c h b _ hv) hz (a.bounded n p d c h b hj hr he) i

end Wiring
end SourceMark
end CatLib.Frobenius
