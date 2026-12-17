/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:14:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedMoves
public import CatLib.FusionCategory.Frobenius.DiagramPlace

/-! # The structural arrows as typed ribbon diagrams

Use the empty boundary for the unit label. Only the chosen cups and
caps between representatives are additional generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Contraction FusionCenter Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ)
    [B : BraidedCategory P.Space] (cup cap : I → ℂˣ)

def lineMark (i : I) : Mark (P.line i) :=
  if h : i = N.unit then by subst i; exact Mark.unit (C := P.Space) (k := ℂ)
  else Mark.atom (k := ℂ) (C := P.Space) (P.line i)

omit B in
theorem lineMark_unit : lineMark P N.unit = Mark.unit (C := P.Space) (k := ℂ) := by simp [lineMark]

abbrev signs : Bool → BraidedCategory P.Space
  | false => B
  | true => reverseBraiding P.Space

def moves := structuralArrows P (signs P) cup cap

def vacuumArrow (i : I) : Bool → Arrow P.line
  | false => moves P cup cap (.cup i)
  | true => moves P cup cap (.cap i)

def srcMark (f : Arrow P.line) := mark (k := ℂ) (L := P.line) (lineMark P) f.src
def tgtMark (f : Arrow P.line) := mark (k := ℂ) (L := P.line) (lineMark P) f.tgt

inductive VacuumArrows : (A D : Shape P.Space) → (A.eval ⟶ D.eval) → Prop where
  | basic (i : I) (b : Bool) :
    VacuumArrows (srcMark P (vacuumArrow P cup cap i b)).tag
      (tgtMark P (vacuumArrow P cup cap i b)).tag
      (eqToHom (srcMark P (vacuumArrow P cup cap i b)).eq ≫ (vacuumArrow P cup cap i b).hom ≫
        eqToHom (tgtMark P (vacuumArrow P cup cap i b)).eq.symm)

theorem fixed_moves (p : PivotalStructure P.Space) (w : AbsoluteValue ℂ ℝ≥0) :
    Contraction.Fixed (L := P.line) (lineMark P) p (VacuumArrows P cup cap) w (moves P cup cap) := by
  intro s
  let m := mark (k := ℂ) (L := P.line) (lineMark P)
  have hu := lineMark_unit P
  have ha (x y z : FusionTree I) := Mark.assoc (m x) (m y) (m z) (p := p) (R := VacuumArrows P cup cap) (w := w)
  have hi (x : FusionTree I) := Mark.units (m x) (p := p) (R := VacuumArrows P cup cap) (w := w)
  have hb (x y : FusionTree I) := Mark.crossing (m x) (m y) (p := p) (R := VacuumArrows P cup cap) (w := w)
  cases s with
  | assoc x y z => exact (ha x y z).1
  | assocInv x y z => exact (ha x y z).2
  | left x =>
    change ((lineMark P N.unit).prod (m x)).Good (m x) _ _ _ _
    rw [hu]
    exact (hi x).1
  | leftInv x =>
    change (m x).Good ((lineMark P N.unit).prod (m x)) _ _ _ _
    rw [hu]
    exact (hi x).2.1
  | right x =>
    change ((m x).prod (lineMark P N.unit)).Good (m x) _ _ _ _
    rw [hu]
    exact (hi x).2.2.1
  | rightInv x =>
    change (m x).Good ((m x).prod (lineMark P N.unit)) _ _ _ _
    rw [hu]
    exact (hi x).2.2.2
  | crossing j x y =>
    cases j
    · exact (hb x y).1
    · exact (hb x y).2
  | cup a => exact Expansion.pure (.change (.basic a false))
  | cap a => exact Expansion.pure (.change (.basic a true))

end CatLib.Frobenius.BraidCoordinates
