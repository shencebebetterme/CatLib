/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:20:56 +08:00
-/
module

public import CatLib.Models.Haagerup.Translation
public import CatLib.Models.Haagerup.Reduced

/-! # All Haagerup pentagons by transparent translations -/

@[expose] public section
namespace CatLib.Haagerup
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {a b c d : Label}

theorem Pentagon.left (h : Pentagon a b c d) : Pentagon (L a) b c d := by
  intro e x p z t
  obtain ⟨e,rfl⟩ := L.surjective e
  obtain ⟨x,rfl⟩ := L.surjective x
  obtain ⟨p,rfl⟩ := L.surjective p
  simp only [F,slide_left]
  exact h e x p z t

theorem Pentagon.second (h : Pentagon a b c d) : Pentagon a (Rg b) (L.symm c) d := by
  intro e x p z t
  obtain ⟨x,rfl⟩ := Rg.surjective x
  obtain ⟨z,rfl⟩ := L.symm.surjective z
  simp only [F,slide_second,slide_first]
  exact h e x p z t

theorem Pentagon.third (h : Pentagon a b c d) : Pentagon a b (Rg c) (L.symm d) := by
  intro e x p z t
  obtain ⟨p,rfl⟩ := Rg.surjective p
  rw [← Equiv.sum_comp Rg]
  simp only [F,slide_right,slide_second]
  exact h e x p z t

theorem Pentagon.right (h : Pentagon a b c d) : Pentagon a b c (Rg d) := by
  intro e x p z t
  obtain ⟨e,rfl⟩ := Rg.surjective e
  obtain ⟨z,rfl⟩ := Rg.surjective z
  obtain ⟨t,rfl⟩ := Rg.surjective t
  simp only [F,slide_right]
  exact h e x p z t

theorem by_shift (r : Bool) (P : Label → Prop) (init : ∀ b, P (base b))
    (step : ∀ a, P a → P (shift r a)) (i : Label) : P i := by
  have cover : ∀ (s : Bool) (j : Label), ∃ b : Bool, j = base b ∨
      j = shift s (base b) ∨ j = shift s (shift s (base b)) := by decide +kernel
  obtain ⟨b,h|h|h⟩ := cover r i
  · exact h.symm ▸ init b
  · exact h.symm ▸ step _ (init b)
  · exact h.symm ▸ step _ (step _ (init b))

theorem pentagon (a b c d : Label) : Pentagon a b c d := by
  revert d c b a
  refine by_shift false _ ?_ (fun i h b c d => (h b c d).left)
  intro i
  refine by_shift true _ ?_ ?_
  · intro j
    refine by_shift true _ ?_ ?_
    · intro k
      exact by_shift true _ (normalized i j k) fun _ h => h.right
    · intro _ h d
      simpa using (h (L d)).third
  · intro _ h c d
    simpa using (h (L c) d).second

end CatLib.Haagerup
