/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.Algebra.Algebra.Pi

/-! # Splitting finite reduced algebras over an algebraically closed field -/

@[expose] public section
namespace CatLib
open scoped Classical
variable (k : Type*) [Field k]

/-- A finite reduced algebra is the product of its residue fields. -/
theorem split_reduced_algebra (A : Type*) [CommRing A] [Algebra k A]
    [FiniteDimensional k A] [IsReduced A] [IsAlgClosed k] :
    ∃ n : ℕ, Nonempty (A ≃ₐ[k] (Fin n → k)) := by
  let : IsArtinianRing A := isArtinian_of_tower k inferInstance
  let := Fintype.ofFinite (MaximalSpectrum A)
  let e (m : MaximalSpectrum A) : (A ⧸ m.asIdeal) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact ⟨_, ⟨((IsArtinianRing.equivPi A).restrictScalars k).trans
    ((AlgEquiv.piCongrRight e).trans
      (AlgEquiv.piCongrLeft' k (fun _ => k) (Fintype.equivFin (MaximalSpectrum A))))⟩⟩

end CatLib
