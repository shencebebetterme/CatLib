/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:44:30 +08:00
-/
module

import CatLib.Classification.RankFive.PerfectQuadratic

/-! # Perfect rank five and the quadratic dimension field -/

open CategoryTheory MonoidalCategory CatLib CatLib.RankFive CatLib.IntrinsicSphericalization
open CatLib.CharacterProjector CatLib.Codegree CatLib.FusionCenter

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

example (rank : Fintype.card (SimpleClass C) = 5) (χ : GrothendieckRing C →+* ℂ)
    (h : dualCodegree χ = 6) :
    ∃ M : Ideal (integralClosure ℤ ℂ), M.IsPrime ∧ M.under ℤ = Ideal.span {(3:ℤ)} ∧
      ∃ ψ : GrothendieckRing C →+* ℂ, ψ ≠ χ ∧ SameReduction M χ ψ := by
  obtain ⟨M,m,u⟩ := prime_above Nat.prime_three
  exact ⟨M,m,by simpa using u,exists_sameReduction_of_nat (rowEquiv rank) m u χ
    (f:=6) (by simpa using h) (by decide)⟩

example (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (χ : GrothendieckRing C →+* ℂ) (int : isIntegralRow χ)
    (out : χ ∉ rowOrbit (Complex.ofRealHom.comp (fusionFPCharacter (C:=C) ℂ)))
    (degree : 2 ≤ Module.finrank ℚ (dimensionField C)) (h : dualCodegree χ = 4) :
    indicatorCoefficient p χ = -1/2 ∨ indicatorCoefficient p χ = 0 ∨
      indicatorCoefficient p χ = 1/2 :=
  indicatorCoefficient_four p hs hp χ out degree h int

example (rank : Fintype.card (SimpleClass C) = 5) (pu : IsPseudoUnitary C)
    (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : Module.finrank ℚ (dimensionField C) = 2) : False :=
  perfect_quadratic_impossible rank pu perfect deg

example (rank : Fintype.card (SimpleClass C) = 5) (perfect : Subsingleton (Skeleton C)ˣ)
    (deg : 2 ≤ Module.finrank ℚ (dimensionField C)) : ¬ IsWeaklyIntegralFusion (C:=C) ℂ :=
  perfect_not_weaklyIntegral rank perfect deg

#print axioms CatLib.IsWeaklyIntegralFusion.exists_integral_nonunit
#print axioms CatLib.RankFive.integral_of_perfect_weak
#print axioms CatLib.RankFive.perfect_not_weaklyIntegral
#print axioms CatLib.Codegree.full_object
#print axioms CatLib.Codegree.exists_sameReduction
#print axioms CatLib.IntrinsicSphericalization.indicatorCoefficient_four
#print axioms CatLib.RankFive.Quadratic.Frame.bounds
#print axioms CatLib.RankFive.Quadratic.Frame.Triple.no_double
#print axioms CatLib.RankFive.Quadratic.Frame.rational_inert
#print axioms CatLib.RankFive.Quadratic.Frame.rational_survivor
#print axioms CatLib.RankFive.Quadratic.Frame.Second.impossible
#print axioms CatLib.RankFive.perfect_quadratic_impossible
