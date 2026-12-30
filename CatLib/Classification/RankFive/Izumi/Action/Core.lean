/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:20:23 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Faces

/-! # Four exceptional labels and the two-copy matrix -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Coeff

theorem wave_eq {m n : ℕ} (h : m ≡ n [MOD 3]) : wave m = wave n :=
  congrArg (fun r => omega^r) h

theorem slot_mod (r : Fin 3) (a : Fin 2) : (slot r a).val ≡ r.val [MOD 3] := by
  rw [slot_val]
  simp [Nat.ModEq]

theorem matrixEntry_eq {m n : ℕ} (h : m ≡ n [MOD 3]) (a b c d : ℕ) :
    matrixEntry m a b c d = matrixEntry n a b c d := by
  unfold matrixEntry
  rw [show m % 3 = n % 3 from h]

theorem turn_slot (r s : Fin 3) (a b : Fin 2) (g : ℕ) :
    turn (slot r a).val g (slot s b).val = turn r.val g s.val := by
  have i := slot_mod r a
  have k := slot_mod s b
  unfold turn
  rw [wave_eq ((k.mul k).add ((Nat.ModEq.refl _).mul i |>.mul ((Nat.ModEq.refl g).add k)))]

def incoming (x : Label) (k l : Fin 3) : ℂ :=
    wave (l.val * (x.val + 2*k.val)) * value .six ((0,(16,0)),(0,(8,0))) / 72

def outgoing (y : Label) (i j : Fin 3) : ℂ :=
  if (i.val + j.val + y.val) % 3 = 0 then
    wave (2 * (i.val+y.val)^2) * value .six ((0,(24,0)),0) / 72
  else 0

theorem incoming_slot {x : Label} (h : x ≠ 3) (k l : Fin 3) (a b : Fin 2) :
    entry 3 3 3 3 x 3 0 0 (slot k a) (slot l b) = if a = b then incoming x k l else 0 := by
  have leg : Legal 3 3 3 3 x 3 0 0 (slot k a) (slot l b) := by
    simp [Legal,rule,small h,(small h).ne,Branch.mult]
  have eq : (slot k a).val / 3 = (slot l b).val / 3 ↔ a = b := by
    change (copy (slot k a)).val = (copy (slot l b)).val ↔ _
    simp [Fin.val_inj]
  rw [value_entry leg]
  simp [numerator,small h,eq]
  split
  · rw [value_rot,incoming,wave_eq ((slot_mod l b).mul
      ((Nat.ModEq.refl x.val).add ((Nat.ModEq.refl 2).mul (slot_mod k a))))]
  · simp

theorem outgoing_slot {y : Label} (h : y ≠ 3) (i j : Fin 3) (a b : Fin 2) :
    entry 3 3 3 3 3 y (slot i a) (slot j b) 0 0 = if a = b then outgoing y i j else 0 := by
  have leg : Legal 3 3 3 3 3 y (slot i a) (slot j b) 0 0 := by
    simp [Legal,rule,small h,(small h).ne,Branch.mult]
  have eq : (slot i a).val / 3 = (slot j b).val / 3 ↔ a = b := by
    change (copy (slot i a)).val = (copy (slot j b)).val ↔ _
    simp [Fin.val_inj]
  have eq' : ((slot i a).val + (slot j b).val + y.val)%3 = (i.val+j.val+y.val)%3 :=
    ((slot_mod i a).add (slot_mod j b)).add (Nat.ModEq.refl y.val)
  rw [value_entry leg]
  simp only [numerator]
  norm_num [small h,eq,eq',outgoing]
  have w := wave_eq ((Nat.ModEq.refl 2).mul (((slot_mod i a).add (Nat.ModEq.refl y.val)).pow 2))
  split_ifs <;> simp_all only [value_rot,value_zero,zero_div] <;> tauto

def coreFactor (i j k l : Fin 3) : ℂ :=
  if l.val = (i.val+j.val)%3 then wave (2*(j.val*j.val+k.val*l.val)) / 72 else 0

theorem core_slot (i j k l : Fin 3) (a b c d : Fin 2) :
    entry 3 3 3 3 3 3 (slot i a) (slot j b) (slot k c) (slot l d) =
      coreFactor i j k l * value .six (matrixEntry (k.val+2*j.val) a b c d) := by
  have leg : Legal 3 3 3 3 3 3 (slot i a) (slot j b) (slot k c) (slot l d) := by
    simp [Legal,rule,Branch.mult]
  have r : (slot l d).val % 3 = l.val := congrArg Fin.val (residue_slot l d)
  have e : ((slot i a).val + (slot j b).val)%3 = (i.val+j.val)%3 :=
    (slot_mod i a).add (slot_mod j b)
  have n := (slot_mod k c).add ((Nat.ModEq.refl 2).mul (slot_mod j b))
  have t := slot_mod j b
  have w := wave_eq ((Nat.ModEq.refl 2).mul
    ((t.mul t).add ((slot_mod k c).mul (slot_mod l d))))
  have f (i : Fin 3) (a : Fin 2) : (slot i a).val / 3 = a.val := congrArg Fin.val (copy_slot i a)
  rw [value_entry leg]
  norm_num [numerator,r,e,coreFactor,f,matrixEntry_eq n]
  split <;> simp [value_rot,w]
  ring

theorem coreFactor_one : coreFactor 0 0 1 0 = 1 / 72 := by
  norm_num [coreFactor,wave]

end CatLib.IzumiXu.Action
