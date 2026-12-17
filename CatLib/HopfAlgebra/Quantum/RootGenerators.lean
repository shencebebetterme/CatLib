/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:53:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Presentation
public import CatLib.HopfAlgebra.Quantum.SL2.Antipode

/-! # Toral commutations and the single-node quantum sl₂ maps -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)

@[simp] theorem K_mul_Kinv (i : ι) : K D i * Kinv D i = 1 := (relations D).inv_right i
@[simp] theorem Kinv_mul_K (i : ι) : Kinv D i * K D i = 1 := (relations D).inv_left i
theorem torus (i j : ι) : K D i * K D j = K D j * K D i := (relations D).torus i j
theorem K_mul_E (i j : ι) : K D i * E D j = D.w i j • (E D j * K D i) := (relations D).pos i j
theorem K_mul_F (i j : ι) : K D i * F D j = (D.w i j)⁻¹ • (F D j * K D i) :=
  (relations D).neg i j

theorem commutator (i : ι) :
    E D i * F D i - F D i * E D i = D.coeff i • (K D i - Kinv D i) := (relations D).comm i

theorem E_mul_F {i j : ι} (h : i ≠ j) : E D i * F D j = F D j * E D i :=
  (relations D).cross i j h

theorem serre_E {i j : ι} (h : i ≠ j) :
    serre (D.param i) (D.mult i j) (E D i) (E D j) = 0 := (relations D).serreE i j h

theorem serre_F {i j : ι} (h : i ≠ j) :
    serre (D.param i) (D.mult i j) (F D i) (F D j) = 0 := (relations D).serreF i j h

/-- EGNO (5.14), in the divided normalization. -/
theorem dividedSerre_E {i j : ι} (h : i ≠ j)
    (hn : quantumFactorial (D.param i) (D.mult i j + 1) ≠ 0) :
    dividedSerre (D.param i) (D.mult i j) (E D i) (E D j) = 0 :=
  (serre_eq_zero_iff_divided _ _ _ _ hn).mp (serre_E D h)

/-- EGNO (5.15), in the divided normalization. -/
theorem dividedSerre_F {i j : ι} (h : i ≠ j)
    (hn : quantumFactorial (D.param i) (D.mult i j + 1) ≠ 0) :
    dividedSerre (D.param i) (D.mult i j) (F D i) (F D j) = 0 :=
  (serre_eq_zero_iff_divided _ _ _ _ hn).mp (serre_F D h)

theorem conjugate_E (i j : ι) : K D i * E D j * Kinv D i = D.w i j • E D j := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

theorem conjugate_F (i j : ι) : K D i * F D j * Kinv D i = (D.w i j)⁻¹ • F D j := by
  rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

private theorem reverse_torus (i : ι) (x : U D) (c : k)
    (h : K D i * x = c • (x * K D i)) : x * Kinv D i = c • (Kinv D i * x) := by
  have e := congrArg (fun z => Kinv D i * z * Kinv D i) h
  simpa only [← mul_assoc, Kinv_mul_K, one_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc (Kinv D i * x), K_mul_Kinv, mul_one] using e

theorem Kinv_mul_K_other (i j : ι) : Kinv D i * K D j = K D j * Kinv D i := by
  simpa using (reverse_torus D i (K D j) 1 (by rw [one_smul, torus])).symm

theorem torus_inv (i j : ι) : Kinv D i * Kinv D j = Kinv D j * Kinv D i := by
  simpa using reverse_torus D j (Kinv D i) 1 (by rw [one_smul, Kinv_mul_K_other])

theorem E_mul_Kinv (i j : ι) : E D j * Kinv D i = D.w i j • (Kinv D i * E D j) :=
  reverse_torus D i _ _ (K_mul_E D i j)

theorem F_mul_Kinv (i j : ι) : F D j * Kinv D i = (D.w i j)⁻¹ • (Kinv D i * F D j) :=
  reverse_torus D i _ _ (K_mul_F D i j)

theorem Kinv_mul_E (i j : ι) : Kinv D i * E D j = (D.w i j)⁻¹ • (E D j * Kinv D i) := by
  rw [E_mul_Kinv, smul_smul, inv_mul_cancel₀ (D.w_ne_zero i j), one_smul]

theorem Kinv_mul_F (i j : ι) : Kinv D i * F D j = D.w i j • (F D j * Kinv D i) := by
  rw [F_mul_Kinv, smul_smul, mul_inv_cancel₀ (D.w_ne_zero i j), one_smul]

/-- Inclusion of the generating symbols at a single node. -/
def node (i : ι) : QuantumSL2Generator → Generator ι
  | .E => .E i
  | .F => .F i
  | .K => .K i
  | .Kinv => .Kinv i

/-- Each node receives the quantum sl₂ algebra for its local parameter. -/
def nodeMap (i : ι) : QuantumSL2 (D.param i) →ₐ[k] U D :=
  QuantumSL2.lift _ (gen D ∘ node i) {
    inv_right := K_mul_Kinv D i
    inv_left := Kinv_mul_K D i
    conjugate_E := by
      simpa only [Datum.w, D.diag, weight_eq, zpow_ofNat, Function.comp_apply, node, K, E, Kinv] using conjugate_E D i i
    conjugate_F := by
      simpa only [Datum.w, D.diag, weight_eq, zpow_ofNat, inv_pow, Function.comp_apply, node,
        K, F, Kinv] using conjugate_F D i i
    commutator := commutator D i }

@[simp] theorem nodeMap_gen (i : ι) (a : QuantumSL2Generator) :
    nodeMap D i (QuantumSL2.gen (D.param i) a) = gen D (node i a) :=
  QuantumSL2.lift_gen _ _ _ _

end CatLib.QuantumGroup
