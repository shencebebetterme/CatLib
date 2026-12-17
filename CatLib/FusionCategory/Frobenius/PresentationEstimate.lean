/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:55:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameLift
public import CatLib.FusionCategory.Frobenius.FiltrationEstimate

/-! # From an integral presentation to a contractive diagonal

Use the comparison theorem over a spherically complete extension.
The section of the trace argument requiring approximate scalar lifts
now takes only source data and structural morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Limits
open scoped NNReal
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E]
    {Word : E → Prop} {s : WordMoves Word} {w : AbsoluteValue ℂ ℝ≥0}

variable [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]
  {F : D ⥤ E} [F.Additive] [F.Linear ℂ] [F.Monoidal]
  {q : PivotalStructure D} (n : SourceNorm q w) (a : IntegralPresentation F s n.r)
  (ha : IsNonarchimedean w) {r : PivotalStructure E}


include n a ha

theorem StructuralMoves.coordinates_of_presentation (m : StructuralMoves s r)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    {B G : E} (hn : 𝟙 B ≠ 0) (hg : Word G)
    (u : ∀ j : SimpleClass E, G ⟶ j.rep) [∀ j, Epi (u j)] :
    ∃ t : WordCoordinates s r w, t.norm.DirectSumBounds ∧ t.norm.HasScalarLifts B := by
  obtain ⟨t,ht⟩ := (n.frames a ha).exists_coordinates r ha m.cup m.eval m.leftInv
    m.right m.rightInv m.cap
  exact ⟨t, t.sums m.sums m.incl m.proj, t.scalarLifts_of_frame
    ((n.frames a ha).target r ha) rfl (fun _ _ => ht) hc hr hn (D := fun _ => G) (fun _ => hg) u⟩

namespace DiagonalObject

variable [Fintype (SimpleClass C)] (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
variable [T.tensor.obj.Monoidal]
    {K : IntermediateField ℚ ℂ} [NumberField K] (v : FinitePlace K)
    (hw : ∀ x : K, (w (x : ℂ) : ℝ) = v x)
    (p : PivotalStructure C) (hp : p.IsSpherical)
    {Allowed : Center C → Prop} (c : SourceNorm (centerPivotal p) w)
    (h : SourceMoves p c.r) (d : PairMoves ℂ T s c.r Allowed)
    (simple : ∀ j : SimpleClass (Center C), Allowed j.rep)
    (gen : Allowed (centralGenerator C))

include hw hp h d simple gen in
theorem contractive_of_presentation (m : StructuralMoves s (delignePivotal ℂ T p))
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w) :
    HasContractiveDiagonal p (centralGenerator C).1 (sumSquares p) w := by
  obtain ⟨u, hu⟩ := exists_covers T
  let : ∀ j, Epi (u j) := hu
  obtain ⟨t, hs, hl⟩ := m.coordinates_of_presentation n a ha hc hr
    (obj_nonzero T) (G := generatorPair T) (d.words gen gen) u
  exact contractive T t v hw p c h d simple gen hp (fun X _ => delignePivotal_left ℂ T p X)
    (fun Y _ => delignePivotal_right ℂ T p hp Y) hs hl gen

end DiagonalObject
end CatLib.Frobenius
