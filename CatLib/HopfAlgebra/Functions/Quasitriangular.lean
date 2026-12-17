/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:55:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Bicharacter

/-! # Quasitriangularity of the function algebra (EGNO 8.3.5) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions

variable {G : Type*} [Group G] [Finite G] (k : Type*) [Field k]

/-- The tensor square of the function algebra is commutative, so conjugating
the coproduct cannot change it. Testing on functions separates the products. -/
theorem quasitriangular_iff_commutative :
    Nonempty (QuasitriangularStructure k (G → k)) ↔ ∀ x y : G, x * y = y * x := by
  classical
  constructor
  · rintro ⟨q⟩ x y
    have eq (f : G → k) : f (y * x) = f (x * y) := by
      have h := q.intertwines f
      rw [mul_comm _ (Coalgebra.comul f), mul_assoc, Units.mul_inv, mul_one] at h
      have hh := congrArg (eval₂ k x y) h
      rw [eval₂_flip] at hh
      exact (comul_apply f y x).symm.trans (hh.trans (comul_apply f x y))
    by_contra ne
    have h := eq (fun z => if z = y * x then 1 else 0)
    simp [ne] at h
  · intro h
    let : CommGroup G := { (inferInstance : Group G) with mul_comm := h }
    exact ⟨ofBicharacter (1 : G →* G →* kˣ)⟩

end CatLib.FiniteFunctions
