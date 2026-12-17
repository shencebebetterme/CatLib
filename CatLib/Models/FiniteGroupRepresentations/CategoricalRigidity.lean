/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:38:08 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.IsocategoricalClassification

/-! # Categorical rigidity of finite groups, Etingof–Gelaki Corollary 1.4 -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]

variable [Finite G] {H : Type} [Group H] [Finite H]

def Rigid (G : Type) [Group G] [Finite G] : Prop :=
  ∀ {H : Type} [Group H] [Finite H], Isocategorical G H → Nonempty (H ≃* G)

theorem trivial_twist (D : Datum G) (S : D.System) (e : D.A = ⊥ ∨ D.A = ⊤) :
    Nonempty (S.Twist ≃* G) := by
  refine ⟨⟨S.label, fun x y => ?_⟩⟩
  change S.label (x*y) = S.label x * S.label y
  rw [S.label_mul]
  rcases e with a|a
  · have t (c : D.A) : c.val = 1 :=
      Subgroup.mem_bot.mp ((show D.A ≤ ⊥ from a.le) c.property)
    rw [t,one_mul]
  · have t : D.q (S.label x) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (by rw [a]; trivial)
    rw [t,S.one_correction,Subgroup.coe_one,one_mul]

theorem obstruction (h : ¬ Rigid G) :
    ∃ (D : Datum G) (m : ℕ), 0 < m ∧ Nat.card D.A = 2^(2*m) ∧ D.A ≠ ⊤ := by
  by_contra n
  apply h
  intro H _ _ eq
  obtain ⟨D,m,e,S,⟨i⟩⟩ := eq.presentation
  have t : D.A = ⊥ ∨ D.A = ⊤ := by
    by_cases z : m = 0
    · left
      apply Subgroup.card_eq_one.mp
      simpa [z] using e
    · exact Or.inr (by_contra fun a => n ⟨D,m,Nat.pos_of_ne_zero z,e,a⟩)
  obtain ⟨j⟩ := trivial_twist D S t
  exact ⟨i.trans j⟩

theorem rigid_of_four_not_dvd (n : ¬ 4 ∣ Nat.card G) : Rigid G := by
  by_contra h
  obtain ⟨D,m,pos,e,_⟩ := obstruction h
  apply n
  apply dvd_trans _ D.A.card_subgroup_dvd_card
  rw [e]
  exact pow_dvd_pow 2 (show 2 ≤ 2*m by omega)

theorem rigid_of_simple [IsSimpleGroup G] : Rigid G := by
  intro H _ _ eq
  obtain ⟨D,_,_,S,⟨i⟩⟩ := eq.presentation
  obtain ⟨j⟩ := trivial_twist D S (IsSimpleGroup.eq_bot_or_eq_top_of_normal _)
  exact ⟨i.trans j⟩

end CatLib.Isocategorical
