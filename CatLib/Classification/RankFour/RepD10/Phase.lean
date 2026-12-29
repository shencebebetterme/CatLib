/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:46:21 +08:00
-/
module

public import CatLib.Classification.RankFour.RepD10.Action

/-! # Fifth roots up to inversion for the dihedral doublets

The two nonunit degree orbits are represented by a generator and its
square. Their twists are mutual inverses. The three form labels are
therefore precisely fifth roots of unity up to inversion.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepD10
open LowRankPointed
set_option backward.isDefEq.respectTransparency false

def phase (t : Fin 3) : ℂ := root ((table t).q (Cyclic.gen 5))

theorem phase_inverse (t : Fin 3) :
    (root ((table t).q (Cyclic.gen 5 ^ 2)) : ℂ) = (phase t)⁻¹ := by
  suffices h : root ((table t).q (Cyclic.gen 5 ^ 2)) =
      (root ((table t).q (Cyclic.gen 5)))⁻¹ by rw [h,Units.val_inv_eq_inv_val]; rfl
  apply eq_inv_of_mul_eq_one_left
  rw [← root_add]
  have z : ∀ i, (table i).q (Cyclic.gen 5 ^ 2) + (table i).q (Cyclic.gen 5) = 0 := by
    decide +kernel
  rw [z,root_zero]

theorem phase_fifth (t : Fin 3) : phase t ^ 5 = 1 := by
  unfold phase
  rw [← Units.val_pow_eq_pow_val,← root_nsmul]
  have h : ∀ i, 5 • (table i).q (Cyclic.gen 5) = 0 := by decide +kernel
  rw [h,root_zero]
  rfl

@[simp] theorem phase_zero : phase 0 = 1 := by
  unfold phase
  rw [show (table 0).q (Cyclic.gen 5) = 0 by decide +kernel,root_zero]
  rfl

theorem phase_injective : Function.Injective phase := by
  intro s t h
  have d : (table s).q (Cyclic.gen 5) = (table t).q (Cyclic.gen 5) :=
    root_injective (Units.ext h)
  exact (show ∀ i j, (table i).q (Cyclic.gen 5) = (table j).q (Cyclic.gen 5) → i = j
    by decide +kernel) s t d

@[simp] theorem phase_eq_one (t : Fin 3) : phase t = 1 ↔ t = 0 :=
  (congrArg (phase t = ·) phase_zero.symm).to_iff.trans phase_injective.eq_iff

theorem phase_eq_inv (s t : Fin 3) : phase s = (phase t)⁻¹ ↔ s = 0 ∧ t = 0 := by
  rw [← phase_inverse]
  constructor
  · intro h
    have d : (table s).q (Cyclic.gen 5) = (table t).q (Cyclic.gen 5 ^ 2) :=
      root_injective (Units.ext h)
    exact (show ∀ i j, (table i).q (Cyclic.gen 5) = (table j).q (Cyclic.gen 5 ^ 2) →
      i = 0 ∧ j = 0 by decide +kernel) s t d
  · rintro ⟨rfl,rfl⟩
    simp [phase_inverse]

theorem zero_form (a : Five) : (cocycle 0).val.2 a a = 1 := by
  rw [diagonal,(show ∀ x, (table 0).q x = 0 by decide +kernel) a,root_zero]

/-- The scalar is one of the two doublet twists of the form. -/
def HasPhase (t : Fin 3) (z : ℂ) : Prop := z = phase t ∨ z = (phase t)⁻¹

theorem HasPhase.fifth {t : Fin 3} {z : ℂ} (h : HasPhase t z) : z ^ 5 = 1 := by
  rcases h with rfl|rfl <;> simp [phase_fifth]

theorem HasPhase.unique {s t : Fin 3} {z : ℂ} (h : HasPhase s z) (k : HasPhase t z) : s = t := by
  rcases h with rfl|rfl <;> rcases k with e|e
  · exact phase_injective e
  · exact ((phase_eq_inv s t).mp e).1.trans ((phase_eq_inv s t).mp e).2.symm
  · exact ((phase_eq_inv t s).mp e.symm).2.trans ((phase_eq_inv t s).mp e.symm).1.symm
  · exact phase_injective (inv_injective e)

theorem HasPhase.inv {t : Fin 3} {z : ℂ} (h : HasPhase t z) : HasPhase t z⁻¹ := by
  rcases h with rfl|rfl
  · exact .inr rfl
  · exact .inl (inv_inv _)

theorem HasPhase.eq_iff {s t : Fin 3} {z w : ℂ} (h : HasPhase s z) (k : HasPhase t w) :
    s = t ↔ z = w ∨ z = w⁻¹ := by
  constructor
  · rintro rfl
    rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact h.unique k
    · exact h.unique k.inv

theorem HasPhase.one_iff {t : Fin 3} {z : ℂ} (h : HasPhase t z) : z = 1 ↔ t = 0 := by
  simpa using (h.eq_iff (show HasPhase 0 1 by simp [HasPhase])).symm

end CatLib.RankFour.RepD10
