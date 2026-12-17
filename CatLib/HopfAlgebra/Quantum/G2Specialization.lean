/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:21:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.G2Vector
public import CatLib.HopfAlgebra.Quantum.IntegralRepresentation
public import CatLib.HopfAlgebra.Quantum.EndNode

/-! # Integral specialization of the seven-dimensional G₂ module

The middle string contributes one nonzero column to each of the
short-root second divided powers. Those entries are 1, even at a
specialization at which the corresponding ordinary squares vanish.
The first two positions of the string give a highest vector for
the other fundamental weight in the tensor square.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.G2Vector
open Lusztig LaurentPolynomial
set_option backward.isDefEq.respectTransparency false

/-- Integral matrix columns with `u` standing for the local quantum integer [2]. -/
def column (R : Type*) [CommRing R] (u : R) (s : Half) (i : Fin 2) (a : Fin 7) :
    ℕ → Fin 7 → R
  | 0 => Pi.basisFun R (Fin 7) a
  | 1 => if active s i a then factor R u a • Pi.basisFun R (Fin 7) (next s a) else 0
  | 2 => if twice s i a then Pi.basisFun R (Fin 7) (next s (next s a)) else 0
  | _ + 3 => 0

variable {k : Type} [Field k] (D : Datum k (Fin 2)) (h : D.A = CartanMatrix.G₂.transpose)

/-- Laurent lift of [2] at node `i`. -/
def two (i : Fin 2) : Coeff := T (D.d i * (-1 : ℤ)) + T (D.d i * (1 : ℤ))

private theorem map_two (φ : Coeff →+* k) (hf : ∀ n, φ (T n) = weight D.q n) (i : Fin 2) :
    φ (two D i) = quantumInteger k (D.param i) 2 := by
  rw [two, map_add, map_local_weight _ _ hf, map_local_weight _ _ hf,
    show (2 : ℤ) = 1 + 1 by rfl, quantumInteger_add, quantumInteger_one, mul_one, mul_one]
  rfl

private theorem column_map (φ : Coeff →+* k) (hf : ∀ n, φ (T n) = weight D.q n)
    (s : Half) (i : Fin 2) (n : ℕ) (a b : Fin 7) :
    φ (column Coeff (two D i) s i a n b) =
      column k (quantumInteger k (D.param i) 2) s i a n b := by
  match n with
  | 0 => by_cases e : b = a <;> simp [column, Pi.basisFun_apply, e]
  | 1 =>
    by_cases e : b = next s a <;> simp only [column] <;> split <;>
      simp [Pi.basisFun_apply, factor, e, apply_ite φ, map_two D φ hf]
  | 2 =>
    by_cases e : b = next s (next s a) <;> simp only [column] <;> split <;>
      simp [Pi.basisFun_apply, e]
  | _ + 3 => simp [column]

theorem divided_basis (s : Half) (i : Fin 2) (n : ℕ) (a : Fin 7) :
    action (generic D) h (divided D s i n) (Pi.basisFun Frac (Fin 7) a) =
      column Frac (quantumInteger Frac ((generic D).param i) 2) s i a n := by
  have hr : action (generic D) h (root D s i) = step (generic D) s i := by
    cases s <;> simp [root, E, F, generator]
  match n with
  | 0 => rw [divided_zero, map_one, Module.End.one_apply, column]
  | 1 => rw [divided_one, hr, step_basis, column]
  | 2 =>
    have he : quantumFactorial ((generic D).param i) 2 =
        quantumInteger Frac ((generic D).param i) 2 := by
      simp [quantumFactorial_succ, quantumInteger_one]
    rw [divided, map_smul, map_pow, hr, LinearMap.smul_apply, step_sq_basis, column]
    split
    · rw [← he]
      exact inv_smul_smul₀ (factorial_ne_zero (D.pos i) 2) _
    · rw [smul_zero]
  | m + 3 =>
    rw [divided, map_smul, map_pow, hr, pow_eq_zero_of_le (by omega) (step_cube _ _ _),
      smul_zero, LinearMap.zero_apply, column]

theorem divided_integral (s : Half) (i : Fin 2) (n : ℕ) (a b : Fin 7) :
    action (generic D) h (divided D s i n) (Pi.basisFun Frac (Fin 7) a) b =
      algebraMap Coeff Frac (column Coeff (two D i) s i a n b) := by
  rw [divided_basis]
  exact (column_map (generic D) _ generic_weight s i n a b).symm

theorem K_integral (i : Fin 2) (a b : Fin 7) :
    action (generic D) h (K (generic D) i) (Pi.basisFun Frac (Fin 7) a) b =
      algebraMap Coeff Frac (T (D.d i * label a i) * Pi.basisFun Coeff (Fin 7) a b) := by
  rw [K, action_gen, generator, diagonal_basis, Pi.smul_apply, smul_eq_mul,
    map_mul, map_local_weight _ _ generic_weight]
  by_cases e : b = a <;> simp [Pi.basisFun_apply, e, Datum.param, generic]

theorem Kinv_integral (i : Fin 2) (a b : Fin 7) :
    action (generic D) h (Kinv (generic D) i) (Pi.basisFun Frac (Fin 7) a) b =
      algebraMap Coeff Frac (T (D.d i * -label a i) * Pi.basisFun Coeff (Fin 7) a b) := by
  rw [Kinv, action_gen, generator, diagonal_basis, Pi.smul_apply, smul_eq_mul,
    weight_inv, map_mul, map_local_weight _ _ generic_weight]
  by_cases e : b = a <;> simp [Pi.basisFun_apply, e, Datum.param, generic]

/-- The specialized action on the free lattice with seven basis vectors. -/
def representation : FiniteModuleRep k (Specialized D) where
  V := ModuleCat.of k (Fin 7 → k)
  finite := inferInstanceAs (FiniteDimensional k (Fin 7 → k))
  ρ := specializeRep D (Fin 7) (action (generic D) h)
    (fun s i n a => ⟨column Coeff (two D i) s i a n, divided_integral D h s i n a⟩)
    (fun i a => ⟨fun b => T (D.d i * label a i) * Pi.basisFun Coeff (Fin 7) a b,
      K_integral D h i a⟩)
    (fun i a => ⟨fun b => T (D.d i * -label a i) * Pi.basisFun Coeff (Fin 7) a b,
      Kinv_integral D h i a⟩)

def basis : Module.Basis (Fin 7) k (representation D h).V := Pi.basisFun k (Fin 7)

theorem dp_basis (s : Half) (i : Fin 2) (n : ℕ) (a : Fin 7) :
    (representation D h).ρ (dp D s i n) (basis D h a) =
      column k (quantumInteger k (D.param i) 2) s i a n := by
  funext b
  exact (specializeRep_apply D (Fin 7) (action (generic D) h) _ _ _ (power D s i n) a _
    (divided_integral D h s i n a) b).trans (column_map D _ (eval_weight _) s i n a b)

theorem toral_basis (a : Fin 7) :
    HasWeight D (representation D h) (label a) (basis D h a) := by
  intro i
  funext b
  refine (specializeRep_apply D (Fin 7) (action (generic D) h) _ _ _ (Lusztig.torus D i) a _
    (K_integral D h i a) b).trans ?_
  change Lusztig.eval D.q (T _ * Pi.basisFun Coeff (Fin 7) a b) =
    weight (D.param i) _ * Pi.basisFun k (Fin 7) a b
  rw [map_mul, map_local_weight _ _ (eval_weight _)]
  by_cases e : b = a <;> simp [Pi.basisFun_apply, e, Datum.param]

theorem dp_one_basis (s : Half) (i : Fin 2) (a : Fin 7) :
    (representation D h).ρ (dp D s i 1) (basis D h a) =
      if active s i a then factor k (quantumInteger k (D.param i) 2) a •
        basis D h (next s a) else 0 := by
  rw [dp_basis, column]
  rfl

theorem dp_two_basis (s : Half) (i : Fin 2) (a : Fin 7) :
    (representation D h).ρ (dp D s i 2) (basis D h a) =
      if twice s i a then basis D h (next s (next s a)) else 0 := by
  rw [dp_basis, column]
  rfl

theorem dp_higher (s : Half) (i : Fin 2) (n : ℕ) :
    (representation D h).ρ (dp D s i (n+3)) = 0 := by
  apply (basis D h).ext
  intro a
  rw [dp_basis, column, LinearMap.zero_apply]

def weightBasis : WeightBasis D (representation D h) (Fin 7) where
  basis := basis D h
  degree := label
  toral := toral_basis D h
  shift s i n a b hb := by
    match n with
    | 0 =>
      simp [Module.Basis.repr_self, Finsupp.single_apply] at hb
      subst b
      simp [funext_iff, displacement]
    | 1 =>
      rw [dp_one_basis] at hb
      split at hb
      next he =>
        by_cases e : b = next s a
        · subst b; exact coord D h s i a he
        simp [Module.Basis.repr_self, Ne.symm e] at hb
      · simp at hb
    | 2 =>
      rw [dp_two_basis] at hb
      split at hb
      next he =>
        simp [Module.Basis.repr_self, Finsupp.single_apply] at hb
        subst b
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp he
        rw [coord D h s i _ h₂, coord D h s i _ h₁, add_assoc]
        congr 1
        funext j
        simp [displacement, two_mul]
      · simp at hb
    | m + 3 => rw [dp_higher] at hb; simp at hb

/-- The seven-dimensional graded weight module, retaining all integral labels. -/
def seven : WeightModule D := ⟨representation D h, Fin 7, weightBasis D h⟩

theorem bound : ∀ a i, -2 ≤ (seven D h).p.degree a i ∧ (seven D h).p.degree a i ≤ 2 := by
  change ∀ (a : Fin 7) i, -2 ≤ label a i ∧ label a i ≤ 2
  decide

theorem highest : GradedHighest (Pi.single 1 1) (seven D h) (basis D h 0) := by
  have e : label 0 = fun j => ((Pi.single (1 : Fin 2) 1 : Fin 2 → ℕ) j : ℤ) := by
    funext j; revert j; decide
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, (basis D h).ne_zero 0, ?_⟩
  · rw [← e]
    exact toral_basis D h 0
  · intro i n hn
    change (representation D h).ρ _ (basis D h 0) = 0
    match n with
    | 0 => omega
    | 1 => rw [dp_one_basis, ite_eq_right (by revert i; decide)]
    | 2 => rw [dp_two_basis, ite_eq_right (by revert i; decide)]
    | m + 3 => rw [dp_higher, LinearMap.zero_apply]
  · intro i n hn
    change (representation D h).ρ _ (basis D h 0) = 0
    match n with
    | 0 => omega
    | 1 =>
      have ha : ¬ active .neg i 0 := by
        fin_cases i
        · decide
        · simp at hn
      rw [dp_one_basis, ite_eq_right ha]
    | 2 =>
      have ha : ¬ twice .neg i 0 := by clear hn; revert i; decide
      rw [dp_two_basis, ite_eq_right ha]
    | m + 3 => rw [dp_higher, LinearMap.zero_apply]
  · change (seven D h).p.proj _ ((seven D h).p.basis (0 : Fin 7)) = _
    rw [WeightBasis.proj_basis]
    split
    · rfl
    next he => exact (he e).elim

include h in
/-- Antisymmetrizing the two highest positions gives the long fundamental weight. -/
theorem realizable_long [CharZero k] : Realizable D (Pi.single 0 1) := by
  refine ⟨_, _, (highest D h).endNode (bound D h) _ ?_⟩
  funext j
  simp only [Pi.add_apply, displacement, h]
  revert j
  decide

include h in
theorem realizable_fundamental [CharZero k] (i : Fin 2) : Realizable D (Pi.single i 1) := by
  fin_cases i
  · exact realizable_long D h
  · exact ⟨_, _, highest D h⟩

end CatLib.QuantumGroup.G2Vector
