/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:14:34 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.MonomialCenter
public import CatLib.Models.TambaraYamagami.Realization

/-! # The even half-braidings on Tambara–Yamagami categories -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open Label CategoryTheory IsSymmetricBicharacter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {A k : Type} [AddCommGroup A] [DecidableEq A] [Fintype A] [Field k]
    {χ : A → A → kˣ} (τ : k) [IsParameterPair χ τ]

/-- The crossing with the extra simple acts by an involution on the support.
Its square on a is the reciprocal bicharacter value at the two labels. -/
structure EvenData (χ : A → A → kˣ) where
  S : Set A
  s : A → A
  closed : ∀ a ∈ S, s a ∈ S
  invol : ∀ a, s (s a) = a
  δ : A → kˣ
  sq : ∀ a ∈ S, δ a * δ (s a) = (χ (s a) a)⁻¹

namespace EvenData
variable (P : EvenData χ)

def move : Label A → Label A → Label A
  | .duality, .grp a => .grp (P.s a)
  | _, a => a

def scalar : Label A → Label A → Label A → k
  | .grp a, .grp b, _ => χ (P.s a) b
  | .grp a, .duality, _ => P.δ a
  | _, _, _ => 1

def crossing : (rules A).MonomialCrossing k where
  support := grp '' P.S
  σ := P.move
  mem := by
    rintro b _ ⟨a,ha,rfl⟩
    cases b
    · exact ⟨a,ha,rfl⟩
    · exact ⟨_,P.closed a ha,rfl⟩
  invol b a := by cases b <;> cases a <;> simp [move,P.invol]
  mul := by
    intro b c t _ h a
    cases b <;> cases c <;> cases t <;> cases a <;> simp_all [move,P.invol]
  channel := by
    rintro _ ⟨a,ha,rfl⟩ b c _
    cases b <;> cases c <;> simp [rules,move,add_comm]
  R := P.scalar
  nz := by rintro _ ⟨a,_,rfl⟩ b c _ _; cases b <;> simp [scalar]

theorem hexagon : P.crossing.Hexagon (recoupling χ τ) := by
  apply P.crossing.of_admissible
  rintro _ ⟨a,ha,rfl⟩ b c d i j hi hd hj he
  change (∑ t, fSymbol χ τ (grp a) b c d i t * P.scalar (grp a) t d *
      fSymbol χ τ b c (P.move c (P.move b (grp a))) d t j) =
    P.scalar (grp a) b i * fSymbol χ τ b (P.move b (grp a)) c d i j *
      P.scalar (P.move b (grp a)) c j
  change (rules A).allows c (P.move c (P.move b (grp a))) j () at hj
  cases b <;> cases c <;> cases i <;> cases j <;> cases d <;>
    simp [move,P.invol] at hi hd hj he
  all_goals subst_vars
  all_goals simp [sum_label,fSymbol,move,P.invol,scalar,ite_mul,mul_ite,add_comm,add_left_comm]
  · rename_i b c
    rw [Finset.sum_eq_single (b+c)]
    · simp [map_add_right (χ := χ)]
    · intro x _ hx; simp [hx]
    · simp
  · rw [IsSymmetricBicharacter.symm (χ := χ),mul_comm]
  · rw [mul_comm]
  · rename_i d
    rw [Finset.sum_eq_single (d-a)]
    · have t : a + (d-a) = d := by abel
      simp only [t,ite_true,map_sub_right (χ := χ),Units.val_mul,Units.val_inv_eq_inv_val]
      rw [mul_right_comm,← Units.val_mul,P.sq a ha,Units.val_inv_eq_inv_val,mul_comm]
    · intro x _ hx
      have h : a + x ≠ d := fun t => hx (by rw [← t]; abel)
      simp [h]
    · simp

def object : Center (Category χ τ) := P.crossing.central _ (P.hexagon τ)

end EvenData
end CatLib.TambaraYamagami
