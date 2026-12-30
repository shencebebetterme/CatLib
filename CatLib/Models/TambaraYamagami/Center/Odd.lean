/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:15:29 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Even
public import CatLib.Models.TambaraYamagami.Lens.Spectrum

/-! # Half-braidings on the extra simple of a Tambara–Yamagami category -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open Label CategoryTheory IsSymmetricBicharacter Bicharacter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
    {χ : A → A → ℂˣ} {τ : ℂ} [IsParameterPair χ τ]

structure OddData (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ] where
  q : Refinements χ
  Δ : ℂ
  sq : Δ ^ 2 = Lens.square χ τ q

namespace OddData
variable (P : OddData χ τ)

omit [DecidableEq A] in
theorem nz : P.Δ ≠ 0 := by
  intro h
  have t := Lens.square_unit χ τ P.q
  rw [← P.sq,h,zero_pow (by decide),norm_zero] at t
  exact zero_ne_one t

def scalar : Label A → Label A → Label A → ℂ
  | _, .grp b, _ => P.q.val b
  | _, .duality, .grp a => P.Δ / P.q.val (-a)
  | _, _, _ => 1

def crossing : (rules A).MonomialCrossing ℂ where
  support := {duality}
  σ _ a := a
  mem _ _ h := h
  invol _ _ := rfl
  mul := by intros; rfl
  channel := by
    intro a ha b c _
    cases a <;> cases b <;> cases c <;> simp [rules,add_comm]
  R := P.scalar
  nz := by intro a _ b c _ _; cases b <;> cases c <;> simp [scalar,P.nz]

omit [DecidableEq A] in
private theorem mixed (b x : A) :
    (χ b (b+x) : ℂ) * (P.Δ / P.q.val (-(b+x))) = (P.q.val b : ℂ) * (P.Δ / P.q.val (-x)) := by
  have r := P.q.property b (-(b+x))
  rw [show b + -(b+x) = -x by abel, map_neg_right (χ := χ)] at r
  rw [r,Units.val_mul,Units.val_mul,Units.val_inv_eq_inv_val]
  field_simp

omit [DecidableEq A] in
private theorem fourier (i j : A) :
    (∑ x, τ * (χ i x : ℂ)⁻¹ * (P.q.val x : ℂ) * (τ * (χ x j : ℂ)⁻¹)) =
    P.Δ / P.q.val (-i) * (τ * (χ i j : ℂ)⁻¹) * (P.Δ / P.q.val (-j)) := by
  calc
    _ = τ ^ 2 * ∑ x, ((shift χ P.q (-i + -j)).val x : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [shift, map_add_left (χ := χ), map_neg_left (χ := χ),
        IsSymmetricBicharacter.symm (χ := χ) x j, Units.val_mul,Units.val_inv_eq_inv_val]
      ring
    _ = _ := by
      rw [shift_sum,P.q.property,map_neg_left (χ := χ),map_neg_right (χ := χ),inv_inv,
        Units.val_mul,Units.val_mul]
      have h : P.Δ ^ 2 = τ * ∑ x, (P.q.val x : ℂ) := P.sq
      field_simp
      linear_combination -τ * h

theorem hexagon : P.crossing.Hexagon (recoupling χ τ) := by
  apply P.crossing.of_admissible
  rintro a ha b c d i j hi hd hj he
  obtain rfl : a = duality := ha
  change (∑ t, fSymbol χ τ duality b c d i t * P.scalar duality t d *
      fSymbol χ τ b c duality d t j) =
    P.scalar duality b i * fSymbol χ τ b duality c d i j * P.scalar duality c j
  change (rules A).allows c duality j () at hj
  cases b <;> cases c <;> cases i <;> cases j <;> cases d <;>
    simp at hi hd hj he
  all_goals subst_vars
  all_goals simp [sum_label,fSymbol,scalar,ite_mul,mul_ite]
  · rw [P.q.property, Units.val_mul, Units.val_mul]; ring
  · rename_i b x
    simpa using P.mixed b x
  · rename_i b x
    rw [mul_comm,mul_comm _ (P.q.val b : ℂ),add_comm x b,add_comm (-b)]
    simpa using P.mixed b x
  · exact P.fourier _ _

def object : Center (Category χ τ) := P.crossing.central _ P.hexagon

end OddData
end CatLib.TambaraYamagami
