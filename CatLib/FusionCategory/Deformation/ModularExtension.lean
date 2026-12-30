/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:39:42 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingBaseChange
public import CatLib.FusionCategory.Deformation.ModularAlgebra

/-! # Modular equations over the field of definition of the numerical data

The joint ideal can be formed over the field containing the phases and
dimensions. Properness is invariant under field extension and detects
realizability in any prescribed algebraically closed extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
universe z
variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] (N : Rules I M)
open MvPolynomial
variable {U K : Type z} [Field K] (f : k →+* K)
  (dual : I → I) (inv : Function.Involutive dual)
  (vac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))
  (θ : I → kˣ) (d : I → k)

omit [Fintype I] in
theorem map_monodromyPolynomial (a b c : I) (i j : N.Slot a b c) :
    MvPolynomial.map f (N.monodromyPolynomial (U := U) θ a b c i j) =
    N.monodromyPolynomial (Units.map f.toMonoidHom ∘ θ) a b c i j := by
  by_cases h : i = j <;> simp [monodromyPolynomial, Matrix.one_apply, h]

omit [Fintype I] [Fintype M] in
theorem map_dimensionPolynomial (a : I) :
    MvPolynomial.map f (N.dimensionPolynomial (U := U) dual inv vac θ d a) =
    N.dimensionPolynomial dual inv vac (Units.map f.toMonoidHom ∘ θ) (f ∘ d) a := by
  simp [dimensionPolynomial]

omit [Fintype I] in
theorem map_modularEquations :
    MvPolynomial.map f '' N.modularEquations (U := U) dual inv vac θ d =
    N.modularEquations dual inv vac (Units.map f.toMonoidHom ∘ θ) (f ∘ d) := by
  rw [modularEquations, Set.image_union, ← Set.range_comp', modularEquations]
  simp only [map_dimensionPolynomial]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨a,b,c,i,j,rfl⟩,rfl⟩
    exact ⟨a,b,c,i,j,N.map_monodromyPolynomial f θ a b c i j⟩
  · rintro ⟨a,b,c,i,j,rfl⟩
    exact ⟨_, ⟨a,b,c,i,j,rfl⟩, N.map_monodromyPolynomial f θ a b c i j⟩

/-- The entire ideal, including its scheme structure, commutes with extension of scalars. -/
theorem map_modularIdeal :
    (N.modularIdeal dual inv vac θ d).map (MvPolynomial.map f) =
      N.modularIdeal dual inv vac (Units.map f.toMonoidHom ∘ θ) (f ∘ d) := by
  rw [modularIdeal, map_symbolIdeal, map_modularEquations, modularIdeal]

variable (K : Type z) [Field K] [Algebra k K]

/-- Properness can be checked before any extension of the coefficient field. -/
theorem modularIdeal_baseChange_ne_top_iff :
    N.modularIdeal dual inv vac (Units.map (algebraMap k K).toMonoidHom ∘ θ)
        (algebraMap k K ∘ d) ≠ ⊤ ↔ N.modularIdeal dual inv vac θ d ≠ ⊤ := by
  rw [← map_modularIdeal, Affine.polynomial_map_ne_top_iff]

/-- The rational points of the original ideal over an arbitrary extension. -/
theorem modularZeroLocus_extension_iff :
    (zeroLocus K (N.modularIdeal dual inv vac θ d)).Nonempty ↔
    ∃ P : N.RigidForm K, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
      B.HasMonodromy (Units.map (algebraMap k K).toMonoidHom ∘ θ) ∧
      P.HasDimensions B (Units.map (algebraMap k K).toMonoidHom ∘ θ) (algebraMap k K ∘ d) := by
  rw [← Affine.polynomial_zeroLocus_map _ K K, map_modularIdeal, modularZeroLocus_nonempty_iff]

/-- Properness over the original field detects solutions over any prescribed
algebraically closed extension. -/
theorem modularIdeal_ne_top_iff_extension [IsAlgClosed K] :
    N.modularIdeal dual inv vac θ d ≠ ⊤ ↔
    ∃ P : N.RigidForm K, P.dual = dual ∧ ∃ B : BraidingSymbols P.data,
      B.HasMonodromy (Units.map (algebraMap k K).toMonoidHom ∘ θ) ∧
      P.HasDimensions B (Units.map (algebraMap k K).toMonoidHom ∘ θ) (algebraMap k K ∘ d) :=
  (Affine.polynomial_ne_top_iff_extension _ K).trans
    (N.modularZeroLocus_extension_iff dual inv vac θ d K)

/-- A prescribed zero dimension rules out even geometric solutions. -/
theorem modularIdeal_eq_top_of_dimension_eq_zero (a : I) (h : d a = 0) :
    N.modularIdeal dual inv vac θ d = ⊤ := by
  by_contra hp
  obtain ⟨P,_,B,_,hd⟩ :=
    (N.modularIdeal_ne_top_iff_extension dual inv vac θ d (AlgebraicClosure k)).mp hp
  exact (hd.isUnit a).ne_zero (by simp [h])

end CatLib.FusionMultiplicity.Rules
