/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:36:34 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ScalarFourier

/-! # Gaussian phase and opposite core products -/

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
open Finset

variable (h : S.WeylForm R coord) (vac : S.cross R 0 0 ≠ 0)
variable [Fintype G]
include h vac


theorem WeylForm.scalar_origin : b 0 = -t₀ := by
  simpa [S.gXg_zero',scalar_zero,h.scalar_sum vac] using (h.scalar_fourier vac 0).symm

private theorem WeylForm.fourier_shift (i l : G) :
    j₀ * (∑ z, β (-z) l * b (z+i)) = β i l * (A l * b l) := by
  rw [← h.scalar_fourier vac,mul_left_comm (β i l)]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun z => β (-z) l * b z),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Equiv.coe_addRight,← mul_assoc,← h.gXg_add,show i + -(z+i) = -z by abel]

omit vac in
private theorem WeylForm.fourier_phase (l : G) :
    (∑ z, β (-z) l * (A z)⁻¹) = A l * ∑ z, (A z)⁻¹ := by
  rw [← Equiv.sum_comp (Equiv.addRight l) (fun z => (A z)⁻¹),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Equiv.coe_addRight,h.scalar_add]
  have hinv : β (-z) l = (β z l)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← h.gXg_add,neg_add_cancel,S.gXg_zero]
  rw [hinv]
  have := h.scalar_ne l
  field_simp

private theorem WeylForm.fourier_square (l : G) :
    j₀ * (∑ z, β (-z) l * (j₀ * ∑ i, b i * b (z+i))) = A l ^ 2 * b l * b (-l) := by
  calc
    _ = j₀ * (∑ i, b i * (j₀ * ∑ z, β (-z) l * b (z+i))) := by
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = A l * b l * (j₀ * ∑ i, β (-i) (-l) * b i) := by
      rw [mul_left_comm (A l * b l),Finset.mul_sum _ _ (A l * b l)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.fourier_shift vac,h.phase_neg,neg_neg]
      ring
    _ = _ := by rw [h.scalar_fourier vac,h.scalar_neg vac]; ring

private theorem WeylForm.fourier_identity (l : G) :
    A l ^ 2 * b l * b (-l) + j₀ * ((∑ z, β (-z) l) * (w₀ * v₀)) =
      A l * (j₀ ^ 3 * ∑ z, (A z)⁻¹) := by
  rw [← h.fourier_square vac,← mul_add,Finset.sum_mul,← Finset.sum_add_distrib]
  calc
    _ = j₀ * (j₀ ^ 2 * ∑ z, β (-z) l * (A z)⁻¹) := by
      rw [Finset.mul_sum _ _ (j₀ ^ 2)]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← mul_add,h.scalar_convolution vac]
      ring
    _ = _ := by rw [h.fourier_phase]; ring

theorem WeylForm.scalar_gauss :
    j₀ ^ 3 * (∑ z, (A z)⁻¹) = t₀ ^ 2 + t₀ := by
  have eq := h.fourier_identity vac 0
  simp [scalar_zero,h.scalar_origin vac,S.gXg_zero'] at eq
  have cn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have p := (eq_div_iff cn).mp (h.scalar_product vac)
  linear_combination -eq + p

theorem WeylForm.scalar_opposite {l : G} (hl : l ≠ 0) :
    A l * b l * b (-l) = t₀ ^ 2 + t₀ := by
  have eq := h.fourier_identity vac l
  have s : (∑ z, β (-z) l) = 0 := by
    change (∑ z, β ((Equiv.neg G) z) l) = 0
    rw [Equiv.sum_comp (Equiv.neg G) (fun z => β z l),h.sum_phase' h.separates,ite_eq_right hl]
  rw [h.scalar_gauss vac,s,zero_mul,mul_zero,add_zero] at eq
  apply mul_left_cancel₀ (h.scalar_ne l)
  linear_combination eq

end CatLib.FusionMultiplicity.NearGroup
