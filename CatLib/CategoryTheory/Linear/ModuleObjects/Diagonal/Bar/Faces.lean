/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:08:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Split


/-! # The coface and codegeneracy formulas of Proposition 7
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

theorem face_slot (i : Fin (n+2)) (j : Fin n) (a : H) :
    (algebra k H).δ i (slot k H j a) =
      interval k H (i.succAbove j.castSucc) (i.succAbove j.succ) a :=
  barAct_slot (δ i).toOrderHom j a

/-- The skipped vertex is weakly before the selected factor. -/
theorem face_before (i : Fin (n+2)) (j : Fin n) (h : i.val ≤ j.val) (a : H) :
    (algebra k H).δ i (slot k H j a) = slot k H j.succ a := by
  rw [face_slot, Fin.succAbove_of_le_castSucc _ _ h,
    Fin.succAbove_of_le_castSucc _ _ (Nat.le.step h)]
  rfl

/-- The skipped vertex lies strictly past the selected factor. -/
theorem face_after (i : Fin (n+2)) (j : Fin n) (h : j.val+1 < i.val) (a : H) :
    (algebra k H).δ i (slot k H j a) = slot k H j.castSucc a := by
  rw [face_slot, Fin.succAbove_of_castSucc_lt i j.castSucc (Nat.lt_trans (Nat.lt_succ_self _) h),
    Fin.succAbove_of_castSucc_lt i j.succ h]
  rfl

/-- The inner coface applies the coproduct in the selected factor. -/
theorem face_at (j : Fin n) (a : H) :
    (algebra k H).δ j.castSucc.succ (slot k H j a) =
      distribute k H (show j.castSucc.castSucc ≤ j.castSucc.succ from Fin.castSucc_lt_succ.le)
        (show j.castSucc.succ ≤ j.succ.succ from Fin.succ_le_succ_iff.mpr Fin.castSucc_lt_succ.le) (comul (R := k) a) := by
  rw [face_slot, Fin.succAbove_succ_self, Fin.succAbove_of_le_castSucc j.castSucc.succ j.succ (le_refl _)]
  exact interval_split _ _ a

theorem face_sum (j : Fin n) {a : H} {ι : Type*} (r : Coalgebra.Repr k a ι) :
    (algebra k H).δ j.castSucc.succ (slot k H j a) =
      ∑ t ∈ r.index, slot k H j.castSucc (r.left t) * slot k H j.succ (r.right t) := by
  rw [face_at, ← r.eq, map_sum]
  simp only [distribute_tmul]
  rfl

theorem degeneracy_slot (i j : Fin (n+1)) (a : H) :
    (algebra k H).σ i (slot k H j a) =
      interval k H (i.predAbove j.castSucc) (i.predAbove j.succ) a :=
  barAct_slot (σ i).toOrderHom j a

theorem degeneracy_before (i : Fin (n+1)) (j : Fin n) (h : i < j.succ) (a : H) :
    (algebra k H).σ i (slot k H j.succ a) = slot k H j a := by
  rw [degeneracy_slot, Fin.predAbove_castSucc_of_lt _ _ h, Fin.predAbove_succ_of_le _ _ h.le]
  rfl

theorem degeneracy_after (i : Fin (n+1)) (j : Fin n) (h : j.castSucc < i) (a : H) :
    (algebra k H).σ i (slot k H j.castSucc a) = slot k H j a := by
  rw [degeneracy_slot, Fin.predAbove_castSucc_of_le _ _ h.le, Fin.predAbove_succ_of_lt _ _ h]
  rfl

/-- The repeated vertex applies the counit, also for the last remaining factor. -/
theorem degeneracy_at (i : Fin (n+1)) (a : H) :
    (algebra k H).σ i (slot k H i a) = algebraMap k (power k H n) (counit (R := k) a) := by
  rw [degeneracy_slot, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self, interval_self]

end CatLib.ModuleObjects.Diagonal.Bar
