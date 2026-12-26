/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The global dimension of a fusion category over an algebraically closed field of characteristic
zero is totally positive.
-/
public import CatLib.NumberTheory.MinpolyRoots
public import CatLib.TensorCategory.GlobalDimSpherical.Properties

@[expose] public section
open CatLib
/-!
# The global dimension is totally positive

* `CatLib.TensorCategory.globalDim_eq_sum_squaredNormOf`: the global dimension of a fusion category over an
  algebraically closed field is the sum of the scalars `d₊ d₋` of the simple objects, for any
  isomorphisms with the double duals.
* `CatLib.TensorCategory.isTotallyPositive_globalDim`: in characteristic zero the global dimension is
  totally positive.  No pivotal structure is used: each scalar `d₊ d₋` is a nonzero root of a
  monic integer polynomial whose complex roots are nonnegative real numbers
  (`CatLib.TensorCategory.exists_monic_aeval_squaredNormOf_out`).
-/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

/-- The global dimension of a fusion category over an algebraically closed field is the sum of
the scalars `d₊ d₋` of the representatives of the classes of simple objects, for any
isomorphisms with the double duals. -/
theorem globalDim_eq_sum_squaredNormOf (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [AdmitsFusion k C] [Fintype (SimpleClass C)]
    (ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C)) :
    globalDim k C = ∑ a : SimpleClass C, squaredNormOfIso k (ψ a) := by
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun a _ => squaredNorm_eq_squaredNormOf k a.rep (ψ a)

/-- The scalar `d₊ d₋` of a representative of a class of simple objects of a fusion category
over an algebraically closed field of characteristic zero is a root of a monic integer
polynomial whose complex roots are nonnegative real numbers. -/
theorem exists_monic_aeval_squaredNormOf_out (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [AdmitsFusion k C] [Fintype (SimpleClass C)]
    (ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C)) (a : SimpleClass C) :
    ∃ P : Polynomial ℤ, P.Monic ∧ Polynomial.aeval (squaredNormOfIso k (ψ a)) P = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  rw [squaredNormOfIso_eq_traces k (ψ a)]
  exact exists_monic_aeval_endScalar_quantumTrace_mul_out k ψ a

/-- **The global dimension is totally positive.**  The global dimension of a fusion category
over an algebraically closed field of characteristic zero is totally positive: every complex
root of its minimal polynomial over `ℚ` is a positive real number (Drinfeld, Gelaki, Nikshych,
Ostrik, §2.4.2). -/
theorem isTotallyPositive_globalDim (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [AdmitsFusion k C] : IsTotallyPositiveAlgebraic (globalDim k C) := by
  classical
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  let ψ₀ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.rep).some
  rw [globalDim_eq_sum_squaredNormOf k C ψ₀]
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  refine IsTotallyPositiveAlgebraic.sum fun a => ?_
  obtain ⟨P, hP, hroot, hnonneg⟩ := exists_monic_aeval_squaredNormOf_out k C ψ₀ a
  refine .of_nonneg_roots ?_ hP hroot hnonneg
  rw [squaredNormOfIso_eq_traces k (ψ₀ a)]
  exact endScalar_quantumTrace_mul_ne_zero k (ψ₀ a)

end CatLib.TensorCategory
