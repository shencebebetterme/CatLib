/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:31:52 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciRule
public import CatLib.FusionCategory.Codegree.Squarefree

/-! # Fibonacci recognition for a square-free formal codegree -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] {f : ℂ}

theorem fibonacci_of_presentation (p : PivotalStructure C)
    (P : RankTwo.Presentation ℂ C) (o : P.n = 1) : Fibonacci.IsForm p := by
  let N := P.fibonacciNumbering o
  exact Fibonacci.recognition p N.label N.unit N.square

/-- Schopieray, Theorem 4.13. The equivalence respects the given pivot. -/
theorem squarefree_spherical (p : PivotalStructure C) (h : Witness C f)
    (sf : Squarefree (absNorm f)) (irr : ¬ ∃ z : ℤ, f = (z:ℂ)) :
    (f = (5 + (Real.sqrt 5:ℂ))/2 ∨ f = (5 - (Real.sqrt 5:ℂ))/2) ∧
      Fibonacci.IsForm p := by
  obtain ⟨r,P,o⟩ := (squarefree_codegrees h sf).resolve_left irr
  exact ⟨r,fibonacci_of_presentation p P o⟩

end CatLib.Codegree
