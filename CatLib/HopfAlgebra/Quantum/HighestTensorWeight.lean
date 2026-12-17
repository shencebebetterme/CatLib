/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:44:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import CatLib.HopfAlgebra.FiniteModuleRep.Braided

/-! # Highest vectors and total weights of quantum-group tensor products -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "C" => FiniteModuleRep k (U D)
/-- A type-one weight vector is a simultaneous eigenvector for all toral generators. -/
def HasWeight (X : C) (χ : ι → ℤ) (x : X.V) : Prop :=
  ∀ i, X.ρ (K D i) x = weight (D.param i) (χ i) • x
/-- Tensoring weight vectors adds their integral weights. -/
theorem tensor_hasWeight {X Y : C} {a b : ι → ℤ} {x : X.V} {y : Y.V}
    (hx : HasWeight D X a x) (hy : HasWeight D Y b y) :
    HasWeight D (FiniteModuleRep.tensor X Y) (a+b) (x ⊗ₜ[k] y) := by
  intro i
  change (FiniteModuleRep.tensor X Y).ρ (K D i) (x ⊗ₜ[k] y) = (weight (D.param i) ((a+b) i) • (x ⊗ₜ[k] y) : X.V ⊗[k] Y.V)
  rw [FiniteModuleRep.tensor_ρ_apply_tmul, (isGroupLike_K D i).comul_eq_tmul_self, TensorProduct.map_tmul,
    FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply, hx, hy]
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul',smul_smul]
  simp [weight,zpow_add,mul_comm]
/-- A tensor of highest vectors is annihilated by every positive Chevalley generator. -/
theorem tensor_annihilated_E {X Y : C} {x : X.V} {y : Y.V}
    (hx : ∀ i, X.ρ (E D i) x = 0) (hy : ∀ i, Y.ρ (E D i) y = 0) (i : ι) :
    (FiniteModuleRep.tensor X Y).ρ (E D i) (x ⊗ₜ[k] y) = 0 := by
  rw [FiniteModuleRep.tensor_ρ_apply_tmul, (isSkewPrimitive_E D i).comul_eq_tmul_add_tmul]
  simp [hx,hy]
/-- An intertwiner, in particular a universal-R braiding, preserves every total weight. -/
theorem hasWeight_map {X Y : C} {a : ι → ℤ} {x : X.V} (hx : HasWeight D X a x) (f : X ⟶ Y) :
    HasWeight D Y a (f.hom.hom x) := by
  intro i
  rw [← f.comm,hx i,map_smul]
private theorem shifted_weight_of_commutes (X : C) {a : ι → ℤ} {x : X.V} (hx : HasWeight D X a x)
    (u : U D) (d : ι → ℤ) (comm : ∀ i, K D i * u = weight (D.param i) (d i) • (u * K D i)) :
    HasWeight D X (a+d) (X.ρ u x) := by
  intro i
  have hh := congrArg (fun t ↦ X.ρ t x) (comm i)
  simp only [map_mul,map_smul,Module.End.mul_apply,LinearMap.smul_apply,hx i] at hh
  rw [hh,smul_smul]
  simp [weight,zpow_add,mul_comm]
theorem hasWeight_E_pow (X : C) {a : ι → ℤ} {x : X.V} (hx : HasWeight D X a x) (j : ι) (n : ℕ) :
    HasWeight D X (fun i ↦ a i + n * D.A i j) (X.ρ (E D j ^ n) x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h := shifted_weight_of_commutes D X ih (E D j) (fun i ↦ D.A i j) (fun i ↦ K_mul_E D i j)
    convert h using 1
    · ext i
      change a i + (n+1:ℕ) * D.A i j = (a i + n * D.A i j) + D.A i j
      push_cast
      ring
    · rw [pow_succ',map_mul,Module.End.mul_apply]
theorem hasWeight_F_pow (X : C) {a : ι → ℤ} {x : X.V} (hx : HasWeight D X a x) (j : ι) (n : ℕ) :
    HasWeight D X (fun i ↦ a i - n * D.A i j) (X.ρ (F D j ^ n) x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have h := shifted_weight_of_commutes D X ih (F D j) (fun i ↦ -(D.A i j)) (fun i ↦ by
      simpa [Datum.w,weight] using K_mul_F D i j)
    convert h using 1
    · ext i
      change a i - (n+1:ℕ) * D.A i j = (a i - n * D.A i j) + -(D.A i j)
      push_cast
      ring
    · rw [pow_succ',map_mul,Module.End.mul_apply]
theorem hasWeight_smul (X : C) {a : ι → ℤ} {x : X.V} (hx : HasWeight D X a x) (c : k) :
    HasWeight D X a (c • x) := fun i ↦ by rw [map_smul,hx i,smul_comm]
end CatLib.QuantumGroup
