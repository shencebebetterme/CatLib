/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.GlobalDimSpherical

/-! # The intrinsic squared norm of an invertible class -/

@[expose] public section
universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalCategory M] [RightRigidCategory M] [AdmitsFusion k M]

omit [IsAlgClosed k] in
/-- No choice of double-dual comparison affects the norm of an invertible object. -/
theorem squaredNormOfIso_eq_one_of_isInvertible {X : M} (hX : CatLib.IsTensorInvertible X)
    (ψ : X ≅ ((Xᘁ : M)ᘁ : M)) : squaredNormOfIso k ψ = 1 := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := M)
  rw [squaredNormOfIso_eq_traces k ψ]
  exact endScalar_quantumTrace_mul_eq_one_of_isInvertible k hX ψ

/-- An invertible simple object has squared norm `1`. -/
theorem squaredNorm_out_eq_one_of_isInvertible {a : SimpleClass M} (ha : CatLib.IsTensorInvertible a.rep) :
    squaredNorm k a.rep = 1 := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := M)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := M)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k a.rep
  rw [squaredNorm_eq_squaredNormOf k a.rep ψ]
  exact squaredNormOfIso_eq_one_of_isInvertible k ha ψ

end CatLib.TensorCategory
