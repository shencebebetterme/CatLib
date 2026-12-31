/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:26:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineFaceVariations

/-! # Preserving conjugacies and avoiding prescribed values at algebraic points -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000


variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

theorem eval_ground (s : Stage) {x : ℂ} (h : x ∈ algebraicClosure ℚ ℂ) :
    atPoint s x = x := by
  let y : Ground := ⟨x,h⟩
  have m : x ∈ ring s := (ring s).algebraMap_mem y
  rw [eval_mem m]
  exact congrArg ((↑) : Ground → ℂ) ((point s).commutes y)

theorem avoid {x a : ℂ} (h : x ≠ a) : ∀ᶠ s in atTop, atPoint s x ≠ a := by
  by_cases q : a ∈ algebraicClosure ℚ ℂ
  · filter_upwards [eventually_mem x,eventually_mem a,eventually_ne (sub_ne_zero.mpr h)]
      with s u v z
    rwa [eval_sub u v,eval_ground s q,sub_ne_zero] at z
  exact Eventually.of_forall fun s e => q
    (e ▸ mem_algebraicClosure_iff.mpr (algebraic s x))

theorem Operators.fixed {I : Type} (T : End ℂ V) :
    Operators (fun _ : I => T) (fun s _ => op s T) := by
  intro i j
  simp only [entry_op]
  exact Tracks.scalar _

theorem op_mul (X Y : End ℂ V) : ∀ᶠ s in atTop, op s (X*Y) = op s X * op s Y := by
  filter_upwards [(Operators.fixed (I := Unit) (X*Y)).same
    ((Operators.fixed X).mul (Operators.fixed Y)) (fun _ => rfl)] with s e
  exact e ()

theorem op_unit {L : End ℂ V} (u : IsUnit L) : ∀ᶠ s in atTop, IsUnit (op s L) := by
  obtain ⟨X,rfl⟩ := u
  filter_upwards [op_mul X.val X.inv,op_mul X.inv X.val] with s a b
  rw [X.val_inv,op_one] at a
  rw [X.inv_val,op_one] at b
  exact ⟨⟨_,_,a.symm,b.symm⟩,rfl⟩

variable [Group.FG G]

theorem NumberAction.fixed (u : NumberAction ρ) : ∀ᶠ s in atTop, action s ρ = ρ := by
  obtain ⟨K,f,e⟩ := u
  filter_upwards [action_eq ρ] with s a
  apply MonoidHom.ext
  intro g
  apply op_ext
  intro i j
  rw [a,entry_op]
  exact eval_ground s (mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨_,e g i j⟩ : K)).map K.val))

theorem keep_conjugacy {π : Representation ℂ G V} {x : G}
    (e : ∃ L : End ℂ V, IsUnit L ∧ L * π x = ρ x * L) :
    ∀ᶠ s in atTop, ∃ L : End ℂ V, IsUnit L ∧ L * action s π x = action s ρ x * L := by
  obtain ⟨L,u,p⟩ := e
  filter_upwards [action_eq π,action_eq ρ,op_mul L (π x),op_mul (ρ x) L,op_unit u]
    with s h k a b m
  exact ⟨_,m,by rw [h,k,← a,← b,p]⟩

end CatLib.Frobenius.AlgebraicPoints
