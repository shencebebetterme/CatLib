/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:22:06 +08:00
-/
import CatLib.AlgebraicGeometry.MatrixDescent.Global

noncomputable section
namespace CatLib.Affine.MatrixDescent

variable {ι : Type*} {d : ι → ℕ} {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed k] [IsAlgClosed K] [IsAlgClosed L]

example (σ τ : K →ₐ[k] L)
    (inj : Function.Injective (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)))
    (S : Set (Arrow d K)) (g : Frames d L)
    (h : ∀ a ∈ S, a.Intertwines σ.toRingHom τ.toRingHom g) :
    ∃ f : Frames d K, ∀ a ∈ S, ∀ i j, ∃ b : k, a.change f i j = algebraMap k K b :=
  exists_ground_frames σ τ inj S (fun _ sub => ⟨g,fun a ha => h a (sub ha)⟩)

#print axioms exists_lift_rational
#print axioms specialize_independent
#print axioms MatrixCoset.Parametrization.nil_iff
#print axioms MatrixCoset.Parametrization.eq_of_vanishing
#print axioms Arrow.Intertwines.triple
#print axioms Specialization.exists_invertible
#print axioms Specialization.intertwines
#print axioms parameter
#print axioms stable_projection
#print axioms intertwines_iff
#print axioms ground_of_eq
#print axioms finite_rational
#print axioms finite_transition
#print axioms adjoin_columns
#print axioms maximal_frames
#print axioms global_transition
#print axioms exists_ground_frames

end CatLib.Affine.MatrixDescent
