/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:14:30 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Repeated and skipped vertices of the bar construction -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
open ModuleObjects.Diagonal ModuleObjects.Diagonal.Bar
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open scoped TensorProduct

example {n : ℕ} (i : Fin (n+1)) (x : H) :
    (algebra k H).σ i (slot k H i x) =
      algebraMap k (power k H n) (Coalgebra.counit (R := k) x) := degeneracy_at i x

example {n : ℕ} (i : Fin n) {x a b : H} (e : Coalgebra.comul (R := k) x = a ⊗ₜ[k] b) :
    (algebra k H).δ i.castSucc.succ (slot k H i x) =
      slot k H i.castSucc a * slot k H i.succ b := by
  rw [face_at,e,distribute_tmul]
  rfl

#print axioms TensorNerve.cons_append
#print axioms TensorNerve.cons_extend
#print axioms ModuleObjects.Diagonal.Bar.interval
#print axioms ModuleObjects.Diagonal.Bar.interval_self
#print axioms ModuleObjects.Diagonal.Bar.interval_total
#print axioms ModuleObjects.Diagonal.Bar.block
#print axioms ModuleObjects.Diagonal.Bar.block_succ
#print axioms ModuleObjects.Diagonal.Bar.block_prefix
#print axioms ModuleObjects.Diagonal.Bar.action_interval
#print axioms ModuleObjects.Diagonal.Bar.act_diagonal
#print axioms ModuleObjects.Diagonal.Bar.act_interval
#print axioms ModuleObjects.Diagonal.Bar.slot
#print axioms ModuleObjects.Diagonal.Bar.slot_zero
#print axioms ModuleObjects.Diagonal.Bar.slot_succ
#print axioms ModuleObjects.Diagonal.Bar.slot_ext
#print axioms ModuleObjects.Diagonal.Bar.barAct_interval
#print axioms ModuleObjects.Diagonal.Bar.barAct_slot
#print axioms ModuleObjects.Diagonal.Bar.barAct_unique
#print axioms ModuleObjects.Diagonal.Bar.unary
#print axioms ModuleObjects.Diagonal.Bar.binary
#print axioms ModuleObjects.Diagonal.Bar.diagonal_two
#print axioms ModuleObjects.Diagonal.Bar.distribute_tmul
#print axioms ModuleObjects.Diagonal.Bar.interval_split
#print axioms ModuleObjects.Diagonal.Bar.interval_sum
#print axioms ModuleObjects.Diagonal.Bar.face_before
#print axioms ModuleObjects.Diagonal.Bar.face_at
#print axioms ModuleObjects.Diagonal.Bar.face_sum
#print axioms ModuleObjects.Diagonal.Bar.face_after
#print axioms ModuleObjects.Diagonal.Bar.degeneracy_before
#print axioms ModuleObjects.Diagonal.Bar.degeneracy_at
#print axioms ModuleObjects.Diagonal.Bar.degeneracy_after
