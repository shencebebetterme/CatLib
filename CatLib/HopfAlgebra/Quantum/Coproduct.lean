/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:54:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootGenerators
public import CatLib.HopfAlgebra.Quantum.SerreCoproduct

/-! # Coproduct and counit for Drinfeld–Jimbo quantum groups (EGNO 5.7.2)

Use the rank-one commutator calculation at every node. For distinct nodes,
symmetrizability cancels the mixed terms. The positive and negative Serre
relations follow from the two skew-primitive identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
open TensorProduct

/-- The values prescribed for comultiplication. -/
def delta : Generator ι → U D ⊗[k] U D
  | .E i => E D i ⊗ₜ[k] K D i + 1 ⊗ₜ[k] E D i
  | .F i => F D i ⊗ₜ[k] 1 + Kinv D i ⊗ₜ[k] F D i
  | .K i => K D i ⊗ₜ[k] K D i
  | .Kinv i => Kinv D i ⊗ₜ[k] Kinv D i

theorem delta_commutator (i : ι) :
    delta D (.E i) * delta D (.F i) - delta D (.F i) * delta D (.E i) =
      D.coeff i • (delta D (.K i) - delta D (.Kinv i)) := by
  have h := congrArg (Algebra.TensorProduct.map (nodeMap D i) (nodeMap D i))
    (QuantumSL2.delta_commutator (D.param i))
  simp only [QuantumSL2.delta, map_mul, map_add, map_sub, map_smul,
    Algebra.TensorProduct.map_tmul, nodeMap_gen, map_one] at h
  exact h

theorem delta_cross {i j : ι} (h : i ≠ j) :
    delta D (.E i) * delta D (.F j) = delta D (.F j) * delta D (.E i) := by
  have mixed : (E D i * Kinv D j) ⊗ₜ[k] (K D i * F D j) =
      (Kinv D j * E D i) ⊗ₜ[k] (F D j * K D i) := by
    rw [E_mul_Kinv, K_mul_F, smul_tmul_smul, D.w_symm j i, mul_inv_cancel₀ (D.w_ne_zero _ _),
      one_smul]
  simp only [delta, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    mixed, E_mul_F D h]
  abel

theorem delta_serre_E {i j : ι} (h : i ≠ j) :
    serre (D.param i) (D.mult i j) (delta D (.E i)) (delta D (.E j)) = 0 := by
  rw [delta, delta, serre_coproduct _ _ _ _ _ _ (torus D i j), serre_E D h,
    zero_tmul, tmul_zero, add_zero]
  · rw [K_mul_E, Datum.w, D.diag]
  · rw [K_mul_E, Datum.w, D.neg_mult h]
  · rw [K_mul_E, D.w_symm j i, Datum.w, D.neg_mult h]

theorem delta_serre_F {i j : ι} (h : i ≠ j) :
    serre (D.param i) (D.mult i j) (delta D (.F i)) (delta D (.F j)) = 0 := by
  rw [delta, delta, serre_coproduct_flip _ _ _ _ _ _ (torus_inv D i j), serre_F D h,
    zero_tmul, tmul_zero, add_zero]
  · rw [Kinv_mul_F, Datum.w, D.diag]
  · rw [Kinv_mul_F, Datum.w, D.neg_mult h]
  · rw [Kinv_mul_F, D.w_symm j i, Datum.w, D.neg_mult h]

theorem delta_relations : Relations D (delta D) where
  inv_right i := by simp [delta, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  inv_left i := by simp [delta, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  torus i j := by
    rw [delta, delta, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      torus D i j]
  pos i j := by
    simp only [delta, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      torus D i j, mul_one, one_mul, tmul_smul, smul_tmul', smul_add]
  neg i j := by
    simp only [delta, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
      Kinv_mul_K_other, mul_one, one_mul, tmul_smul, smul_tmul', smul_add]
  comm := delta_commutator D
  cross _ _ h := delta_cross D h
  serreE _ _ h := delta_serre_E D h
  serreF _ _ h := delta_serre_F D h

/-- The comultiplication is an algebra map on the quotient. -/
def coproduct : U D →ₐ[k] U D ⊗[k] U D := lift D _ (delta_relations D)

@[simp] theorem coproduct_gen (i : Generator ι) : coproduct D (gen D i) = delta D i :=
  lift_gen _ _ _ _

/-- The values prescribed for the counit. -/
def epsilon (k : Type*) [Field k] : Generator ι → k
  | .E _ | .F _ => 0
  | .K _ | .Kinv _ => 1

theorem epsilon_relations : Relations D (epsilon k) := by
  have zero (a : ℤ) (q : kˣ) (n : ℕ) : adString q a (0 : k) 0 (n + 1) = 0 := by
    simp [adString_succ, bracket]
  constructor <;> intros <;> simp [epsilon, serre, zero]

/-- The counit is an algebra map on the quotient. -/
def augmentation : U D →ₐ[k] k := lift D _ (epsilon_relations D)

@[simp] theorem augmentation_gen (i : Generator ι) :
    augmentation D (gen D i) = epsilon k i := lift_gen _ _ _ _

end CatLib.QuantumGroup
