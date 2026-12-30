/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:34:30 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ScalarBlocks
public import CatLib.FusionCategory.NearGroup.FourExceptional

/-! # Linear and quadratic Fourier equations for the near-group core -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I M G D : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Unique D] {N : Rules I M} {S : NearGroup N G}
  {R : N.Recoupling ℂ} {coord : G × D ≃ M}

set_option quotPrecheck false
local notation "β" => S.gXg R
local notation "A" => (S.scalars R coord).phase
local notation "b" => (S.scalars R coord).core
local notation "j₀" => (S.scalars R coord).turn
local notation "w₀" => S.capValue R coord
local notation "v₀" => S.cupValue R coord
local notation "t₀" => S.cross R 0 0
local notation "e" => singleLabel coord

variable (h : S.WeylForm R coord) (vac : S.cross R 0 0 ≠ 0)
variable [Fintype G]
include h vac


theorem WeylForm.scalar_fourier (l : G) :
    j₀ * (∑ i, β (-i) l * b i) = A l * b l := by
  have eq := S.core_cap_turn R (e 0) (e 0) (e 0) (e l)
  simp only [← (e).sum_comp] at eq
  simp [h.scalar_core vac,h.scalar_cap vac,h.scalar_rotation vac,S.gXg_zero',
    scalar_zero,ite_mul,mul_ite] at eq
  apply mul_right_cancel₀ (h.scalar_units vac).2.1
  rw [mul_assoc (A l),← eq,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have nz := h.scalar_ne l
  field_simp

omit h vac in
private theorem balance {x : ℂ} (nx : x ≠ 0) (y z w : ℂ) :
    y * (x⁻¹ * z) * (x * w) = z * (y * w) := by
  field_simp

theorem WeylForm.scalar_sum :
    j₀ * (∑ i, b i) = -t₀ := by
  have eq := h.core_cap_linear vac (e 0) (e 0)
  simp only [← (e).sum_comp] at eq
  simp [h.scalar_core vac,h.scalar_cap vac,h.scalar_rotation vac,S.gXg_zero,S.gXg_zero',
    scalar_zero,ite_mul,mul_ite,add_eq_zero_iff_neg_eq,h.scalar_neg vac] at eq
  simp only [balance (h.scalar_ne _),← Finset.mul_sum,← Finset.sum_mul] at eq
  apply mul_right_cancel₀ (h.scalar_units vac).2.1
  rw [neg_mul,mul_comm t₀,← eq,mul_assoc,neg_neg]

theorem WeylForm.scalar_convolution (l : G) :
    j₀ * (∑ i, b i * b (l+i)) + w₀ * v₀ = j₀ ^ 2 * (A l)⁻¹ := by
  have eq := h.core_quadratic vac (e 0) (e 0) (e l) (e 0)
  simp only [← (e).sum_comp] at eq
  simp [h.scalar_core vac,h.scalar_cap vac,h.scalar_cup vac,h.scalar_rotation vac,
    S.gXg_zero,S.gXg_zero',scalar_zero,ite_mul,mul_ite,add_eq_zero_iff_neg_eq,
    h.scalar_neg vac] at eq
  simp only [balance (h.scalar_ne _),← Finset.mul_sum] at eq
  rw [eq]
  ring

end CatLib.FusionMultiplicity.NearGroup
