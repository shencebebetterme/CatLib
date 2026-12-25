/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:07:48 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Formula


/-! # Splitting a bar interval by the coproduct
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}

variable {i j p : Fin (n+1)} (h : i ≤ j) (e : j ≤ p)

/-- Two adjacent intervals, allowing either of them to collapse. -/
def cuts : Fin 3 →o Fin (n+1) where
  toFun := Fin.cases i (fun t => Fin.cases j (fun _ => p) t)
  monotone' := by
    refine Fin.monotone_iff_le_succ.mpr ?_
    intro x
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · exact h
    · exact e

/-- Place a two-tensor on the two blocks meeting at the cut. -/
def distribute (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H]
    {i j p : Fin (n+1)} (h : i ≤ j) (e : j ≤ p) : H ⊗[k] H →ₐ[k] power k H n :=
  (barAct k H (cuts h e)).comp (binary k H).toAlgHom

theorem distribute_tmul (a b : H) :
    distribute k H h e (a ⊗ₜ[k] b) = interval k H i j a * interval k H j p b := by
  change barAct k H (cuts h e) (binary k H (a ⊗ₜ[k] b)) = _
  rw [binary_tmul, map_mul, barAct_slot, barAct_slot]
  rfl

theorem interval_split (a : H) :
    interval k H i p a = distribute k H h e (comul (R := k) a) := by
  change _ = barAct k H (cuts h e) (binary k H (comul (R := k) a))
  rw [← diagonal_two, barAct_diagonal]
  rfl

include h e in
/-- The formula in any presentation of the coproduct as a finite sum. -/
theorem interval_sum {a : H} {ι : Type*} (r : Coalgebra.Repr k a ι) :
    interval k H i p a =
      ∑ t ∈ r.index, interval k H i j (r.left t) * interval k H j p (r.right t) := by
  rw [interval_split h e, ← r.eq, map_sum]
  simp only [distribute_tmul]

end CatLib.ModuleObjects.Diagonal.Bar
