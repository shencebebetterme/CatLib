/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:39:16 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Spectrum

/-! # Lens-space surgery sums for the three families of central labels -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ) (τ σ : ℂ)
    [IsParameterPair χ τ] [IsParameterPair ψ σ]
local notation "N" => (Fintype.card A : ℂ)

/-- Either square root can be used, since the labels occur in pairs. -/
def root (c : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)).choose

theorem root_sq (c : ℂ) : root c ^ 2 = c :=
  (IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)).choose_spec

/-- The two invertibles on the diagonal have total weight two. Off the
diagonal a dimension-two label is counted twice by ordered pairs. -/
def ordinary (j : ℕ) := 2 * ∑ a : A, ∑ b : A, ((χ a b : ℂ)⁻¹)^j

def defect (j : ℕ) := (N) * ∑ q : Refinements χ,
  (root (square χ τ q) ^ j + (-root (square χ τ q)) ^ j)

def twistSum (j : ℕ) := ordinary χ j + defect χ τ j

/-- The center surgery presentation of L(j,1) with the twist convention of Lemma 1.1. -/
def value (j : ℕ) := twistSum χ τ j / (2 * (N))^2

include τ in
theorem ordinary_eq (j : ℕ) : ordinary χ j = 2 * ((N) * torsion A j) := by
  have e (a : A) : ∑ b, ((χ a b : ℂ)⁻¹)^j =
      (N) * if j • a = 0 then 1 else 0 := by
    have z := sum_bicharacter_eq_ite (χ := χ) (-(j • a))
    simp only [IsSymmetricBicharacter.map_neg_left (χ := χ),nsmul_left χ,Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val,neg_eq_zero] at z
    simp_rw [inv_pow,z]
    split <;> simp
  simp_rw [ordinary,e,← Finset.mul_sum,torsion_sum]

theorem twist_odd {j : ℕ} (hj : Odd j) :
    twistSum χ τ j = 2 * ((N) * torsion A j) := by
  simp [twistSum,ordinary_eq χ τ,defect,hj.neg_pow]

theorem twist_even (j : ℕ) :
    twistSum χ τ (2*j) = 2 * (N) * (torsion A (2*j) + spectrum χ τ j) := by
  simp only [twistSum,ordinary_eq χ τ,defect,pow_mul,neg_sq,root_sq,Finset.sum_add_distrib,spectrum]
  ring

theorem odd {j : ℕ} (hj : Odd j) :
    value χ τ j = torsion A j / (2*(N)) := by
  rw [value,twist_odd χ τ hj]
  field_simp

theorem even (j : ℕ) :
    value χ τ (2*j) = (torsion A (2*j) + spectrum χ τ j) / (2*(N)) := by
  rw [value,twist_even]
  field_simp

end CatLib.TambaraYamagami.Lens
