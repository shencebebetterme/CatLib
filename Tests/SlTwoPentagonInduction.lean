/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:08:51 +08:00
-/
import CatLib.Models.SlTwo.GeneratorPentagon
import CatLib.Models.SlTwo.RacahPentagonFactors
import CatLib.Models.SlTwo.LevelOne

/-! Test pentagon induction before imposing coherence and read off the
signed factors of a boundary example at level one. -/

open CategoryTheory
open CatLib CatLib.SlTwo CatLib.SlTwo.Racah

section
variable {C : Type*} [Category* C] (A : TensorReassociation C) {Z T W : C}

-- Only the final input T needs an epimorphism. There is no ambient monoidal instance.
example (hz : A.PentagonAt Z) (ht : A.PentagonAt T)
    (epi : ∀ U V, Epi (A.α U V T)) (r : Retract W (A.tensor Z T)) : A.PentagonAt W :=
  (hz.tensor ht epi).of_retract r

end

-- The two walls of the alcove each contribute a single term.
example (f : Weight 3 → ℂ) : neighborSum 0 f = f 1 := by simp [neighborSum]
example (f : Weight 3 → ℂ) : neighborSum 3 f = f 2 := by simp [neighborSum]

-- Read the generator identity from the known level-one recoupling system.
example : GeneratorPentagon (k := 1) (by decide) LevelOne.data.F := by
  apply (generatorPentagon_iff (by decide) LevelOne.data.recoupling.coefficients).mpr
  intro a b c e x p z t
  exact LevelOne.data.pentagon a b c _ e x p z t

-- At level one both lower neighbors occur, so the fourth coefficient has a minus sign.
example :
    let w := frame 1 1 0 1 1 1 0 0 0
    racahF 1 1 1 1 1 0 0 =
      ((-1 * Real.sqrt (w.M 1 * w.T 1 / (qdim 1 1 * qdim 1 1)) : ℝ) : ℂ) := by
  exact fourth_eq (k := 1) (a := 1) (b := 0) (c := 1) (e := 1) (x := 1) (p := 0)
    (z := 0) (t := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

-- The only intermediate label is y = 1, the up neighbor of t = 0.
example :
    let w := frame 1 1 0 1 1 1 0 0 0
    racahF 1 1 1 1 1 0 0 * racahF 1 0 1 1 0 1 0 =
      ((-1 * Real.sqrt (w.V 1 * w.Q 1 / (qdim 1 1 * qdim 1 1 * qdim 1 1 * qdim 1 0)) : ℝ) : ℂ) := by
  exact second_mul_third_eq (k := 1) (a := 1) (b := 0) (c := 1) (e := 1) (x := 1)
    (p := 0) (z := 0) (t := 0) (y := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false (by decide)

#print axioms CatLib.TensorReassociation.PentagonAt.tensor
#print axioms CatLib.TensorReassociation.PentagonAt.of_retract
#print axioms CatLib.FusionChannels.SupportedCoefficients.channelPentagon_iff
#print axioms CatLib.SlTwo.racahF_pentagon_of_generator
#print axioms CatLib.SlTwo.Racah.fourth_eq
#print axioms CatLib.SlTwo.Racah.second_mul_third_eq
