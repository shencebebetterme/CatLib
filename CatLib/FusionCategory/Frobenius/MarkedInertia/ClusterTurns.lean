/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:49:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.CollisionData

/-! # Specializing the turn of a cluster with prescribed residues
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open Shrinking Filter
open scoped unitInterval
variable {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {Q : Type} [Group Q]
    {m : ℕ} {V : ValuationSubring ℂ} {k : Type} [Field k]
    {j : k →+* IsLocalRing.ResidueField V}
    {A : Set (Fin n)} {a : Ordered n} {u : Punctured}
    {v : Fin n → k} {s : k}

variable (hn : 0 < n) (ha : Separated a A 0)

def turned (u : Punctured) : Path (normalize hn a u) (normalize hn a u) :=
  (turn ha).map (continuous_normalize hn continuous_id continuous_const)

theorem edge_residue (values : ∀ i, Reduces j (a.val i) (v i)) (e : Edge n) :
    Residual towards V (fun l t =>
      ((rotate ha (radius l) t).val e.val.1 - (rotate ha (radius l) t).val e.val.2) /
        (if diff e ∈ vanishing A then spin (radius l) t else 1)) (j (edgeTerm A v e.val.1 e.val.2)) := by
  have small (i) : Residual towards V (fun l t => spin (radius l) t * a.val i) 0 :=
    Residual.of_limit (fun t => by simpa using (spin_zero t).mul_const (a.val i))
  have val (i) := (values i).const towards
  by_cases x : e.val.1 ∈ A <;> by_cases y : e.val.2 ∈ A <;>
    simp only [rotate,swivel_val,x,y,ite_true,ite_false,vanishing_iff,and_self,and_false,
      false_and,div_one,edgeTerm,map_neg,map_sub]
  · apply ((val _).sub (val _)).congr
    intro l t
    rw [← mul_sub,mul_div_cancel_left₀ _ (spin_ne _ _)]
  · simpa only [zero_sub] using (small e.val.1).sub (val e.val.2)
  · simpa only [sub_zero] using (val e.val.1).sub (small e.val.2)
  exact (val _).sub (val _)

theorem turn_direction (C : Cluster A v s) (values : ∀ i, Reduces j (a.val i) (v i))
    (sum : Reduces j u.val s) :
    Specified towards V j (fun l t => normalize hn (rotate ha (radius l) t) u)
      (vanishing A) (terms A v s) := by
  refine ⟨C.nonzero,fun l => spin (radius l),fun _ _ => 1,fun _ _ => one_ne_zero,
    fun l => spin_ne _,spin_zero,?_⟩
  rintro (_|(_|e))
  · simpa [form,terms,vanishing,diff] using (Residual.one (u := towards) (V := V))
  · apply (sum.const towards).congr
    intro l t
    have ne : some none ∉ vanishing A := by simp [vanishing,diff]
    simp only [ne,mul_one,ite_false,div_one]
    exact (shift_sum hn _ _).symm
  apply (edge_residue ha values e).congr
  intro l t
  rw [mul_one]
  exact congrArg (· / _) (shift_diff (rotate ha _ _) u.val _ _).symm

theorem turn_shrinks_to (C : Cluster A v s) (values : ∀ i, Reduces j (a.val i) (v i))
    (sum : Reduces j u.val s) :
    ShrinksTo V j (vanishing A) (terms A v s) (turned hn ha u) :=
  contract_to (fun r t => normalize hn (rotate ha r t) u)
    (continuous_normalize hn (continuous_rotate ha) continuous_const)
    (fun r => by rw [rotate_closed]) (fun t => by rw [rotate_initial]; rfl)
    (turn_direction hn ha C values sum)

theorem turn_once {e : Edge n} (h : diff e ∈ vanishing A) :
    Once (turned hn ha u) (diff e) := by
  obtain ⟨x,y⟩ := (vanishing_iff _).mp h
  refine ⟨_,sub_ne_zero.mpr (a.2.ne e.2),fun t => ?_⟩
  change (shift (turn ha t) u.val).val e.val.1 - (shift (turn ha t) u.val).val e.val.2 = _
  rw [shift_diff,turn_val,swivel_val,swivel_val,ite_eq_left x,ite_eq_left y,← mul_sub,mul_comm]
  rfl

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
