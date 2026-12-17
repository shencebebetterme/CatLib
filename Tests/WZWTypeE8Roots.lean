/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:12:34 +08:00
-/
import CatLib.Modular.WZW.TypeE8Roots

/-! # Enumeration of the factors in the E₈ Weyl product -/

open CatLib CatLib.WZW DynkinType
set_option backward.isDefEq.respectTransparency false

noncomputable section
local instance : Fintype E₈.PositiveRoot := E₈.positiveRootFintype

example : Fintype.card E₈.PositiveRoot = 120 := by
  obtain ⟨e,_⟩ := TypeE8.positiveRoots
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

example {k : ℕ} (a : Weight E₈ k) (f : ℤ → ℂ) :
    ∏ i, f (a.rootExponent i) = ∏ j, f (TypeE8.position a.val j) := by
  obtain ⟨e,he⟩ := TypeE8.positiveRoots
  rw [← e.prod_comp]
  simp only [he]

#print axioms TypeE8.onLattice_step
#print axioms TypeE8.step_coroot
#print axioms TypeE8.coroot_step
#print axioms TypeE8.positiveRoots
