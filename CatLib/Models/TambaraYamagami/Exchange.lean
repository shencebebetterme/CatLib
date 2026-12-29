/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:32:37 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Hexagon
public import CatLib.Models.TambaraYamagami.BraidingParameter

/-! # Exchange coefficients of a Tambara–Yamagami braiding

The coefficients that exchange the two duality objects are the eigenvalues
on the summands of their square. They alone recover both parameters. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.BraidingParameter
open Label FSymbol Bicharacter IsSymmetricBicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {χ : A → A → ℂˣ} {τ : ℂ} [IsParameterPair χ τ]
    (p : BraidingParameter χ τ)

/-- The standard exchange matrix, zero on forbidden channels. -/
def exchange : Label A → Label A → Label A → ℂ
  | .grp a, .grp b, .grp c => if a+b=c then χ a b else 0
  | .grp a, .duality, .duality => p.q.val a
  | .duality, .grp a, .duality => p.q.val a
  | .duality, .duality, .grp c => p.α / p.q.val c
  | _, _, _ => 0

omit [IsParameterPair χ τ] in
theorem exchange_zero {a b c : Label A} (h : ¬allowed a b c) : p.exchange a b c = 0 := by
  cases a <;> cases b <;> cases c <;> simp_all [allowed,exchange]

theorem inverse_exchange : IsInverseBraiding allowed p.exchange p.reverse.exchange := by
  intro a b c
  cases a <;> cases b <;> cases c <;>
    simp [exchange,allowed,reverse,inverseRefinement,Units.val_inv_eq_inv_val]
  · rename_i a b c
    rw [IsSymmetricBicharacter.symm (χ:=χ) b a,add_comm b a]
    split <;> simp [← Units.val_mul,p.pairing_sq]
  · field_simp [p.α_ne_zero]

omit [DecidableEq A] in
private theorem middle (b z : A) :
    (χ b (b+z) : ℂ) * (p.α / (p.q.val (b+z) : ℂ)) =
      (p.q.val b : ℂ) * (p.α / (p.q.val z : ℂ)) := by
  rw [map_add_right (χ:=χ),← p.diagonal b,p.q.property b z]
  simp only [Units.val_mul,Units.val_pow_eq_pow_val]
  field_simp

omit [DecidableEq A] in
private theorem fourier (x z : A) :
    ∑ y, τ * (↑((χ x y)⁻¹) : ℂ) * (p.q.val y : ℂ) * (τ * (↑((χ y z)⁻¹) : ℂ)) =
      p.α / p.q.val x * (τ * (↑((χ x z)⁻¹) : ℂ)) * (p.α / p.q.val z) := by
  calc
    _ = τ ^ 2 * ∑ y, ((shift χ p.q (x+z)).val y : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [shift,p.pairing_inv,map_add_left (χ:=χ),Units.val_mul,
        IsSymmetricBicharacter.symm (χ:=χ) y z]
      ring
    _ = _ := by
      rw [shift_sum,p.q.property x z,← mul_div_assoc,pow_two,mul_assoc,
        ← Lens.square,← p.square,Units.val_inv_eq_inv_val]
      simp only [Units.val_mul]
      ring

/-- Both hexagons hold, the second by applying this theorem to the reverse
parameters. The four-duality-object row is a shifted quadratic Gauss sum. -/
theorem hexagon : HexagonForward (fSymbol χ τ) p.exchange := by
  apply hexagon_iff_rows.mpr
  constructor
  · intro a b c
    simp [exchange,map_add_right (χ:=χ)]
  · intro a b
    simp [exchange,IsSymmetricBicharacter.symm (χ:=χ) b a,mul_comm]
  · intro a c
    simp [exchange,mul_comm]
  · intro b c
    simp only [exchange,p.q.property b c,Units.val_mul]
    ring
  · intro a d
    simp only [exchange,add_sub_cancel,ite_true,map_sub_right (χ:=χ)]
    rw [p.pairing_inv,← p.diagonal a,Units.val_mul,Units.val_pow_eq_pow_val]
    ring
  · exact p.middle
  · intro x c
    simp only [exchange,add_comm x c,mul_comm]
    simpa only [mul_comm] using p.middle c x
  · exact p.fourier

/-- Two standard exchanges agreeing on the duality square agree everywhere. -/
theorem ext_of_eigenvalues {p' : BraidingParameter χ τ}
    (e : ∀ a, p.exchange .duality .duality (.grp a) = p'.exchange .duality .duality (.grp a)) :
    p = p' := by
  have h : p.α = p'.α := by simpa [exchange,p.q.property.zero,p'.q.property.zero] using e 0
  refine BraidingParameter.ext (Subtype.ext (funext fun a => Units.ext ?_)) h
  have h' := e a
  simp only [exchange,h] at h'
  exact mul_left_cancel₀ p'.α_ne_zero ((div_eq_div_iff (Units.ne_zero _) (Units.ne_zero _)).mp h').symm

end CatLib.TambaraYamagami.BraidingParameter
