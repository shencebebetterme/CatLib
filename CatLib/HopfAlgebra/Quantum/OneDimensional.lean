/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:30:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldJimbo
public import Mathlib.Data.Set.Card

/-! # One-dimensional representations of the Drinfeld–Jimbo algebra

The Cartan generator at each node acts by an independent sign. The
classification works at every admissible parameter, including roots of
unity. In characteristic two the two signs coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)

private theorem character_zero (χ : U D →ₐ[k] k) (i : ι) {x : U D} {a : k}
    (ha : a ≠ 1) (h : K D i * x = a • (x * K D i)) : χ x = 0 := by
  have nz : χ (K D i) ≠ 0 := left_ne_zero_of_mul (show χ (K D i) * χ (Kinv D i) ≠ 0 by
    rw [← map_mul, K_mul_Kinv, map_one]; exact one_ne_zero)
  have e := congrArg χ h
  rw [map_mul, map_smul, map_mul, smul_eq_mul, mul_comm (χ (K D i))] at e
  by_contra ne
  exact ha ((mul_eq_right₀ (mul_ne_zero ne nz)).mp e.symm)

/-- The root vectors act trivially and the toral generators act by signs. -/
theorem character_generators (χ : U D →ₐ[k] k) (i : ι) :
    χ (E D i) = 0 ∧ χ (F D i) = 0 ∧ (χ (K D i) = 1 ∨ χ (K D i) = -1) := by
  have hw : D.w i i ≠ 1 := by
    rw [Datum.w, D.diag, weight_eq, zpow_ofNat, sq]
    intro e
    exact D.admissible i (eq_inv_of_mul_eq_one_left e)
  refine ⟨character_zero D χ i hw (K_mul_E D i i),
    character_zero D χ i (inv_ne_one.mpr hw) (K_mul_F D i i), sq_eq_one_iff.mp ?_⟩
  have e := congrArg χ (commutator D i)
  rw [map_sub, map_mul, map_mul, mul_comm, sub_self, map_smul, map_sub, smul_eq_mul] at e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (D.coeff_ne_zero i))
  rw [sq, congrArg (χ (K D i) * ·) eq, ← map_mul, K_mul_Kinv, map_one]

/-- Values of the generators in the representation with assigned signs. -/
def signValue (s : ι → ↥({1, -1} : Set k)) : Generator ι → k
  | .E _ | .F _ => 0
  | .K i | .Kinv i => s i

theorem sign_relations (s : ι → ↥({1, -1} : Set k)) :
    Relations D (signValue s) := by
  have inv (i : ι) : (s i : k) * s i = 1 := by
    rw [← sq, sq_eq_one_iff]
    exact (s i).property
  refine ⟨inv, inv, fun i j => mul_comm .., ?_, ?_, ?_, ?_,
    (epsilon_relations D).serreE, (epsilon_relations D).serreF⟩ <;> intros <;> simp [signValue]

/-- Evaluation on the torus gives the entire character set. -/
def characterEquiv : (U D →ₐ[k] k) ≃ (ι → ↥({1, -1} : Set k)) where
  toFun χ i := ⟨χ (K D i), (character_generators D χ i).2.2⟩
  invFun s := lift D _ (sign_relations D s)
  left_inv χ := hom_ext_EFK D
    (fun i => (lift_gen D _ _ (.E i)).trans (character_generators D χ i).1.symm)
    (fun i => (lift_gen D _ _ (.F i)).trans (character_generators D χ i).2.1.symm)
    (fun i => lift_gen D _ _ (.K i))
  right_inv s := funext fun i => Subtype.ext (lift_gen D _ (sign_relations D s) (.K i))

@[simp] theorem characterEquiv_apply (χ : U D →ₐ[k] k) (i : ι) :
    (characterEquiv D χ i : k) = χ (K D i) := rfl

@[simp] theorem characterEquiv_symm_gen (s : ι → ↥({1, -1} : Set k)) (x : Generator ι) :
    (characterEquiv D).symm s (gen D x) = signValue s x :=
  lift_gen D _ (sign_relations D s) x

-- Write a scalar endomorphism as its value at one.
local notation "endScalar" =>
  AlgEquiv.symm (AlgEquiv.trans (AlgEquiv.toOpposite k k) (AlgEquiv.moduleEndSelf k))

/-- One-dimensional representations in the endomorphism-algebra convention. -/
def oneDimensionalEquiv : (U D →ₐ[k] Module.End k k) ≃ (ι → ↥({1, -1} : Set k)) :=
  (AlgEquiv.arrowCongr AlgEquiv.refl (endScalar)).trans (characterEquiv D)

@[simp] theorem oneDimensionalEquiv_apply (σ : U D →ₐ[k] Module.End k k) (i : ι) :
    (oneDimensionalEquiv D σ i : k) = σ (K D i) 1 := rfl

@[simp] theorem oneDimensionalEquiv_symm_gen (s : ι → ↥({1, -1} : Set k)) (x : Generator ι)
    (z : k) : (oneDimensionalEquiv D).symm s (gen D x) z = signValue s x * z := by
  change z * (characterEquiv D).symm s (gen D x) = _
  rw [characterEquiv_symm_gen, mul_comm]

/-- The generator equations for one-dimensional representations. -/
theorem oneDimensional_generators (σ : U D →ₐ[k] Module.End k k) (i : ι) :
    σ (E D i) = 0 ∧ σ (F D i) = 0 ∧ (σ (K D i) = 1 ∨ σ (K D i) = -1) := by
  have h := character_generators D ((endScalar).toAlgHom.comp σ) i
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_zero (endScalar),
    ← map_one (endScalar), ← map_neg (endScalar), (endScalar).injective.eq_iff] using h

/-- Away from characteristic two there are two independent choices at each node. -/
theorem card_oneDimensional [Finite ι] [NeZero (2 : k)] :
    Nat.card (U D →ₐ[k] Module.End k k) = 2 ^ Nat.card ι := by
  have h : (1 : k) ≠ -1 := by
    intro e
    exact NeZero.ne (2 : k) (by rw [← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]; exact e)
  rw [Nat.card_congr (oneDimensionalEquiv D), Nat.card_fun, Nat.card_coe_set_eq, Set.ncard_pair h]

end CatLib.QuantumGroup
