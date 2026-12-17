/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:47:35 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Minuscule
public import CatLib.HopfAlgebra.Quantum.IntegralRepresentation
public import CatLib.HopfAlgebra.Quantum.WeightBasis
public import CatLib.HopfAlgebra.Quantum.HighestQuotient

/-! # Integral minuscule modules for the divided-power quantum group

On the generic fiber all divided powers of order two or more vanish.
The remaining columns are integral, so this computes the specialized
action even when the relevant quantum factorial vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Lusztig LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι Ω : Type u} [Field k] [Fintype Ω] [DecidableEq Ω]
  (D : Datum k ι) (o : MinusculeOrbit D.A Ω)

/-- Initial coordinate for a nonzero raising or lowering step. -/
def source : Half → ℤ
  | .pos => -1
  | .neg => 1

/-- The same zero-one columns work on the generic fiber, the free
Laurent lattice and the special fiber. -/
def column (R : Type*) [CommRing R] (s : Half) (i : ι) (a : Ω) : ℕ → Ω → R
  | 0 => Pi.basisFun R Ω a
  | 1 => if o.label a i = source s then Pi.basisFun R Ω (o.reflect i a) else 0
  | _ + 2 => 0

private theorem column_map {R : Type*} [CommRing R] (φ : Coeff →+* R)
    (s : Half) (i : ι) (n : ℕ) (a b : Ω) :
    φ (o.column D Coeff s i a n b) = o.column D R s i a n b := by
  match n with
  | 0 => by_cases h : b = a <;> simp [column, Pi.basisFun_apply, h]
  | 1 =>
    by_cases h : b = o.reflect i a <;> simp only [column] <;> split <;>
      simp [Pi.basisFun_apply, h]
  | _ + 2 => simp [column]

omit [DecidableEq Ω] in
theorem divided_basis (s : Half) (i : ι) (n : ℕ) (a : Ω) :
    o.action (generic D) (divided D s i n) (Pi.basisFun Frac Ω a) =
      o.column D Frac s i a n := by
  have hr : o.action (generic D) (root D s i) = o.step Frac (source s) i := by
    cases s <;> simp [root, E, F, generator, source]
  match n with
  | 0 => rw [divided_zero, map_one, Module.End.one_apply, column]
  | 1 => rw [divided_one, hr, step_basis, column]
  | m + 2 =>
    have hz := o.step_sq (generic D) i (source s) (by cases s <;> decide)
    rw [divided, map_smul, map_pow, hr, pow_eq_zero_of_le (by omega) hz, smul_zero,
      LinearMap.zero_apply, column]

theorem divided_integral (s : Half) (i : ι) (n : ℕ) (a b : Ω) :
    o.action (generic D) (divided D s i n) (Pi.basisFun Frac Ω a) b =
      algebraMap Coeff Frac (o.column D Coeff s i a n b) := by
  rw [o.divided_basis, column_map]

theorem K_integral (i : ι) (a b : Ω) :
    o.action (generic D) (K (generic D) i) (Pi.basisFun Frac Ω a) b =
      algebraMap Coeff Frac (T (D.d i * o.label a i) * Pi.basisFun Coeff Ω a b) := by
  rw [K, action_gen, generator, diagonal_basis, Pi.smul_apply, smul_eq_mul,
    map_mul, map_local_weight _ _ generic_weight]
  by_cases h : b = a <;> simp [Pi.basisFun_apply, h, Datum.param, generic]

theorem Kinv_integral (i : ι) (a b : Ω) :
    o.action (generic D) (Kinv (generic D) i) (Pi.basisFun Frac Ω a) b =
      algebraMap Coeff Frac (T (D.d i * -o.label a i) * Pi.basisFun Coeff Ω a b) := by
  rw [Kinv, action_gen, generator, diagonal_basis, Pi.smul_apply, smul_eq_mul,
    weight_inv, map_mul, map_local_weight _ _ generic_weight]
  by_cases h : b = a <;> simp [Pi.basisFun_apply, h, Datum.param, generic]

/-- The finite-dimensional module over Lusztig's specialization. -/
def representation : FiniteModuleRep k (Specialized D) where
  V := ModuleCat.of k (Ω → k)
  finite := inferInstanceAs (FiniteDimensional k (Ω → k))
  ρ := specializeRep D Ω (o.action (generic D))
    (fun s i n a => ⟨o.column D Coeff s i a n,o.divided_integral D s i n a⟩)
    (fun i a => ⟨fun b => T (D.d i * o.label a i) * Pi.basisFun Coeff Ω a b,
      o.K_integral D i a⟩)
    (fun i a => ⟨fun b => T (D.d i * -o.label a i) * Pi.basisFun Coeff Ω a b,
      o.Kinv_integral D i a⟩)

/-- Distinguished orbit basis after specialization. -/
def basis : Module.Basis Ω k (o.representation D).V := Pi.basisFun k Ω

theorem dp_basis (s : Half) (i : ι) (n : ℕ) (a : Ω) :
    (o.representation D).ρ (dp D s i n) (o.basis D a) = o.column D k s i a n := by
  funext b
  exact (specializeRep_apply D Ω (o.action (generic D)) _ _ _ (power D s i n) a _
    (o.divided_integral D s i n a) b).trans (o.column_map D _ _ _ _ _ _)

theorem toral_basis (a : Ω) :
    HasWeight D (o.representation D) (o.label a) (o.basis D a) := by
  intro i
  funext b
  refine (specializeRep_apply D Ω (o.action (generic D)) _ _ _ (Lusztig.torus D i) a _
    (o.K_integral D i a) b).trans ?_
  change Lusztig.eval D.q (T _ * Pi.basisFun Coeff Ω a b) =
    weight (D.param i) _ * Pi.basisFun k Ω a b
  rw [map_mul, map_local_weight _ _ (eval_weight _)]
  by_cases h : b = a <;> simp [Pi.basisFun_apply, h, Datum.param]

theorem dp_one_basis (s : Half) (i : ι) (a : Ω) :
    (o.representation D).ρ (dp D s i 1) (o.basis D a) =
      if o.label a i = source s then o.basis D (o.reflect i a) else 0 := by
  rw [dp_basis, column]
  rfl

theorem dp_higher (s : Half) (i : ι) (n : ℕ) :
    (o.representation D).ρ (dp D s i (n + 2)) = 0 := by
  apply (o.basis D).ext
  intro a
  rw [dp_basis, column, LinearMap.zero_apply]

/-- Every orbit basis vector has its exact integral degree. -/
def weightBasis : WeightBasis D (o.representation D) Ω where
  basis := o.basis D
  degree := o.label
  toral := o.toral_basis D
  shift s i n a b h := by
    match n with
    | 0 =>
      simp [Module.Basis.repr_self, Finsupp.single_apply] at h
      subst b
      simp [funext_iff, displacement]
    | 1 =>
      rw [dp_one_basis] at h
      split at h
      next he =>
        simp [Module.Basis.repr_self, Finsupp.single_apply] at h
        subst b
        funext j
        cases s <;> simp [o.coord, he, source, displacement, sub_eq_add_neg]
      · simp at h
    | n + 2 => rw [dp_higher] at h; simp at h

/-- At any dominant orbit point the full highest-vector relations hold. -/
theorem highest (a : Ω) (μ : ι → ℕ) (ha : ∀ i, o.label a i = (μ i : ℤ)) :
    BoundedHighest D μ (o.representation D) (o.basis D a) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [o.toral_basis D a i, ha]
  · intro i n hn
    match n with
    | 0 => omega
    | 1 => rw [dp_one_basis, ha, source, ite_eq_right (by omega)]
    | n + 2 => rw [dp_higher, LinearMap.zero_apply]
  · intro i n hn
    match n with
    | 0 => omega
    | 1 => rw [dp_one_basis, ha, source, ite_eq_right (by omega)]
    | n + 2 => rw [dp_higher, LinearMap.zero_apply]

end CatLib.QuantumGroup.MinusculeOrbit
