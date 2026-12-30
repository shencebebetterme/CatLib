/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:41:13 +08:00
-/
import CatLib.FusionCategory.Deformation.FiniteSymbols

open CatLib.FusionMultiplicity MvPolynomial

universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Field k] (N : Rules I M) (dual : I → I) (inv : Function.Involutive dual)
  (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))
  (θ : I → kˣ) (d : I → k)

-- The prescribed dimensions can be arbitrary elements of the coefficient field.
example (h : N.modularIdeal dual inv vac θ d ≠ ⊤) (a : I) : d a ≠ 0 :=
  fun e => h (N.modularIdeal_eq_top_of_dimension_eq_zero dual inv vac θ d a e)

-- Any solution descends to some finite subextension of a chosen
-- algebraically closed field. No embedding of K into L is needed.
example (K L : Type z) [Field K] [Field L] [Algebra k K] [Algebra k L] [IsAlgClosed L]
    (h : (zeroLocus K (N.modularIdeal dual inv vac θ d)).Nonempty) :
    ∃ E : IntermediateField k L, FiniteDimensional k E ∧
      ∃ P : N.RigidForm E, P.dual = dual ∧ ∃ B : Rules.BraidingSymbols P.data,
        B.HasMonodromy (Units.map (algebraMap k E).toMonoidHom ∘ θ) ∧
        P.HasDimensions B (Units.map (algebraMap k E).toMonoidHom ∘ θ) (algebraMap k E ∘ d) := by
  apply (N.modularIdeal_ne_top_iff_finite dual inv vac θ d L).mp
  intro e
  rw [e, zeroLocus_top] at h
  exact Set.not_nonempty_empty h

-- The rational-point test makes no algebraic closedness assumption.
example (h : (zeroLocus k (N.modularIdeal dual inv vac θ d)).Nonempty) :
    ∃ P : N.RigidForm k, P.dual = dual ∧ ∃ B : Rules.BraidingSymbols P.data,
      B.HasMonodromy θ ∧ P.HasDimensions B θ d :=
  (N.modularZeroLocus_nonempty_iff dual inv vac θ d).mp h

#print axioms Rules.modularIdeal_with_ne_top_iff
#print axioms Rules.modularIdeal_ne_top_iff_extension
#print axioms Rules.modularIdeal_ne_top_iff_finite
#print axioms Rules.modularIdeal_baseChange_ne_top_iff
#print axioms Rules.modularIdeal_eq_top_of_dimension_eq_zero
