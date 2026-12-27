/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:54:45 +08:00
-/
import CatLib.Topology.LensSpace.Weighted

/-! Coordinate symmetries and the surgery model of the lens space. -/

open CatLib.LensSpace.Geometry

example (p : ℕ) [NeZero p] (q : ℤ) (hq : q ≡ 1 [ZMOD p] ∨ q ≡ -1 [ZMOD p]) :
    Nonempty (Space p ≃ₜ Weighted p q) := by
  have h : Nonempty (Weighted p (-1) ≃ₜ Weighted p q) :=
    Weighted.nonempty_homeomorph (Or.inr (by simpa [or_comm] using hq))
  exact ⟨(Weighted.surgery p).symm.trans h.some⟩

example : Nonempty (Weighted 7 2 ≃ₜ Weighted 7 3) :=
  Weighted.nonempty_homeomorph (Or.inl (Or.inr (by decide)))

#print axioms Weighted.nonempty_homeomorph
#print axioms Weighted.surgery
#print axioms Weighted.covering
