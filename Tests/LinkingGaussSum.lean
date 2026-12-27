/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:58:21 +08:00
-/
import CatLib.ModularFunctor.CyclicSurgery

/-! # Matrix presentations and the cyclic ribbon model -/

open CategoryTheory CatLib CatLib.ModularFunctor Matrix

noncomputable section
variable (N : ℕ) [NeZero N]

example : ModularTensorCategory ℂ (CyclicSurgery.Model (linkingRoot_isPrimitiveRoot N)) :=
  inferInstance

example : linkingGaussSum N (linkingRoot N) (0 : Matrix (Fin 1) (Fin 1) ℤ) = (N : ℂ) := by
  rw [linkingGaussSum_zero, Fintype.card_fin, pow_one]

example : linkingGaussSum N (linkingRoot N) (0 : Matrix (Fin 0) (Fin 0) ℤ) = 1 :=
  linkingGaussSum_empty _

example {m : ℕ} (d : Fin m → ℤˣ) :
    linkingGaussSum N (linkingRoot N) (diagonal fun i => (d i : ℤ)) = 1 := by
  obtain ⟨hp, hn⟩ := quadraticGaussSum_ne_zero_of_admissible
    (quadraticGaussSum_admissible (linkingRoot_isPrimitiveRoot N))
  exact linkingGaussSum_diagonal (Complex.exp_ne_zero _) hp hn (fun i => (d i).isUnit)

-- Slide the first component over the second, allowing either sign.
example {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.IsSymm) (s : ℤ) :
    linkingGaussSum N (linkingRoot N) (transvection 0 1 s * A * (transvection 0 1 s)ᵀ) =
      linkingGaussSum N (linkingRoot N) A := by
  obtain ⟨h₂, hN⟩ := quadraticGaussSum_periods
    (quadraticGaussSum_admissible (linkingRoot_isPrimitiveRoot N))
  exact linkingGaussSum_slide h₂ hN hA (by decide) s

#print axioms Matrix.IsHermitian.posInertia_congr
#print axioms Matrix.quadraticGaussSum_eq_sum_of_representatives
#print axioms Matrix.quadraticGaussSum_ne_zero_of_admissible
#print axioms norm_quadraticGaussSum_one
#print axioms linkingGaussSum_reorient
#print axioms linkingGaussSum_slide
#print axioms linkingGaussSum_eq_of_stable_congr
#print axioms linkingGaussSum_eq_surgeryScalar_of_det_ne_zero
#print axioms CyclicSurgery.modular_of_labels
#print axioms CyclicSurgery.modular
#print axioms CyclicSurgery.tensorLines
#print axioms CyclicSurgery.dimension
#print axioms CyclicSurgery.twist
#print axioms CyclicSurgery.globalDimension
#print axioms CyclicSurgery.pointedColourSum_eq
#print axioms CyclicSurgery.linkingGaussSum_eq_pointedColourSum
