/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:06:16 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerBialgebra
public import CatLib.HopfAlgebra.Quantum.DividedPowerRelations
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! # Weights and highest vectors for the divided-power specialization

At roots of unity the condition on a highest vector must include all
positive divided powers. A high divided power need not vanish merely
because the ordinary power does. The tensor product proof uses every
term of the specialized divided-power coproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial CategoryTheory TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)

/-- Displacement of the toral eigenvalue under a simple divided power. -/
def displacement (s : Half) (j : ι) (n : ℕ) (i : ι) : ℤ :=
  n * (match s with | .pos => D.A i j | .neg => -D.A i j)

private theorem generic_commute (s : Half) (j : ι) (n : ℕ) (i : ι) :
    K (generic D) i * root D s j ^ n =
      weight ((generic D).param i) (displacement D s j n i) •
        (root D s j ^ n * K (generic D) i) := by
  let r := match s with | Half.pos => D.A i j | Half.neg => -D.A i j
  have he : K (generic D) i * root D s j =
      weight ((generic D).param i) r • (root D s j * K (generic D) i) := by
    unfold r
    cases s with
    | pos => exact K_mul_E (generic D) i j
    | neg =>
      have h := K_mul_F (generic D) i j
      rw [Datum.w_inv, weight_inv] at h
      exact h
  induction n with
  | zero => simp [displacement, weight_zero]
  | succ n ih =>
    rw [pow_succ, show displacement D s j (n+1) i = displacement D s j n i + r by
      simp [displacement, r, add_mul]]
    exact weight_mul _ ih he

/-- The exact exponent shift persists at every order after specialization. -/
theorem torus_dp (s : Half) (j : ι) (n : ℕ) (i : ι) :
    specialize D (torus D i) * dp D s j n =
      weight (D.param i) (displacement D s j n i) •
        (dp D s j n * specialize D (torus D i)) := by
  have e : torus D i * power D s j n =
      (T (D.d i * displacement D s j n i) : Coeff) • (power D s j n * torus D i) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_smul, Subalgebra.coe_mul,
      ← IsScalarTower.algebraMap_smul Frac, map_local_weight _ _ generic_weight]
    change K (generic D) i * divided D s j n = weight ((generic D).param i) _ •
      (divided D s j n * K (generic D) i)
    rw [divided, mul_smul_comm, smul_mul_assoc, generic_commute, smul_comm]
  rw [dp, ← map_mul, e, specialize_smul, map_local_weight _ _ (eval_weight _), map_mul]
  rfl

local notation "C" => FiniteModuleRep k (Specialized D)

/-- The simultaneous torus eigenspace condition.
Weights differing by periods can have the same eigenvalues. -/
def HasWeight (X : C) (a : ι → ℤ) (x : X.V) : Prop :=
  ∀ i, X.ρ (specialize D (torus D i)) x = weight (D.param i) (a i) • x

/-- On a weight vector the inverse torus acts by the opposite exponent. -/
theorem HasWeight.torusInv_apply {D : Datum k ι} {X : FiniteModuleRep k (Specialized D)}
    {a : ι → ℤ} {v : X.V} (h : HasWeight D X a v) (i : ι) :
    X.ρ (specialize D (torusInv D i)) v = weight (D.param i) (-a i) • v := by
  have e : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
    (generator_relations D).inv_left i
  calc
    _ = X.ρ (specialize D (torusInv D i))
        (weight (D.param i) (-a i) • weight (D.param i) (a i) • v) := by
      rw [smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]
    _ = _ := by
      rw [← h i, map_smul, ← Module.End.mul_apply, ← map_mul, e, map_one, Module.End.one_apply]

/-- The explicit-datum form of `HasWeight.torusInv_apply`. -/
theorem HasWeight.inv {X : C} {μ : ι → ℤ} {x : X.V} (hx : HasWeight D X μ x) (i : ι) :
    X.ρ (specialize D (torusInv D i)) x = weight (D.param i) (-(μ i)) • x :=
  hx.torusInv_apply i

/-- All divided powers shift the torus eigenvalues by their root degrees. -/
theorem hasWeight_dp {X : C} {a : ι → ℤ} {x : X.V} (hx : HasWeight D X a x)
    (s : Half) (j : ι) (n : ℕ) :
    HasWeight D X (a + displacement D s j n) (X.ρ (dp D s j n) x) := by
  intro i
  have h := congrArg (fun u => X.ρ u x) (torus_dp D s j n i)
  simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply, hx i] at h
  rw [h, smul_smul, Pi.add_apply, weight_add, mul_comm]

/-- A vector of torus weight `a` killed by every `Eᵢ⁽ⁿ⁾` with `n > 0`. -/
structure Highest (X : C) (a : ι → ℤ) (x : X.V) : Prop where
  weight : HasWeight D X a x
  killed : ∀ i n, 0 < n → X.ρ (dp D .pos i n) x = 0

theorem Highest.map {X Y : C} {a : ι → ℤ} {x : X.V} (hx : Highest D X a x) (f : X ⟶ Y) :
    Highest D Y a (f.hom.hom x) := by
  constructor
  · intro i
    rw [← f.comm, hx.weight i, map_smul]
  · intro i n hn
    rw [← f.comm, hx.killed i n hn, map_zero]

variable [CharZero k]

theorem tensor_hasWeight {X Y : C} {a b : ι → ℤ} {x : X.V} {y : Y.V}
    (hx : HasWeight D X a x) (hy : HasWeight D Y b y) :
    HasWeight D (FiniteModuleRep.tensor X Y) (a + b) (x ⊗ₜ[k] y) := by
  intro i
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (specialize D (torus D i))) = _
  rw [specializedCoproduct_torus, TensorProduct.map_tmul,
    FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply, hx, hy]
  change _ = (weight (D.param i) ((a + b) i) • (x ⊗ₜ[k] y) : X.V ⊗[k] Y.V)
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
  simp [weight_add, mul_comm]

/-- Highest vectors tensor to a highest vector of the sum weight, even at
the first vanishing quantum factorial and above. -/
theorem Highest.tensor {X Y : C} {a b : ι → ℤ} {x : X.V} {y : Y.V}
    (hx : Highest D X a x) (hy : Highest D Y b y) :
    Highest D (FiniteModuleRep.tensor X Y) (a + b) (x ⊗ₜ[k] y) := by
  refine ⟨tensor_hasWeight D hx.weight hy.weight, ?_⟩
  intro i n hn
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change TensorProduct.map _ _ (specializedCoproduct D (dp D .pos i n)) = _
  rw [coproduct_pos, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [map_smul, TensorProduct.map_tmul, FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply]
  have he := Finset.mem_antidiagonal.mp hp
  by_cases h : 0 < p.1
  · rw [hx.killed i _ h, TensorProduct.zero_tmul, smul_zero]
  · rw [map_mul, Module.End.mul_apply, hy.killed i _ (by omega), map_zero,
      TensorProduct.tmul_zero, smul_zero]

end CatLib.QuantumGroup.Lusztig
