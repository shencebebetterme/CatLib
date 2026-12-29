/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:57:26 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Table
public import CatLib.FusionCategory.Center.NumberedInductionGram
public import CatLib.FusionCategory.Finiteness.IntegralRank

/-! # The three invertible columns of the A₄ central restriction matrix

Each of these columns has squared norm four, and any pair has dot
product one. The three pairwise intersections must coincide. Otherwise
the dimensions of the central simples over the tensor unit violate the
divisibility theorem for central induction. It follows that each
nonunit line lifts to an invertible central object.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory Finset FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "T" => RankFour.Model.repA4.table

namespace Gram
variable {Z : Type*} [Fintype Z]

theorem overlap {v x g j : Z → ℕ}
    (vv : ∑ b, v b * v b = 4) (vx : ∑ b, v b * x b = 2)
    (vg : ∑ b, v b * g b = 1) (vj : ∑ b, v b * j b = 1)
    (dvd : ∀ b, v b ≠ 0 → v b + 3*x b + g b + j b ∣ 12)
    (u : Z) (hu : v u = 1) (xu : x u = 0) (gu : g u = 0) (ju : j u = 0) :
    ∃ b, v b = 1 ∧ g b = 1 ∧ j b = 1 := by
  by_contra no
  have le (b : Z) (_ : b ∈ univ) :
      v b * x b + v b * g b + v b * j b ≤ v b * v b := by
    by_cases vb : v b = 0
    · simp [vb]
    have d := dvd b vb
    have bound (f : Z → ℕ) : v b * f b ≤ ∑ a, v a * f a :=
      single_le_sum (f := fun a => v a * f a) (fun _ _ => Nat.zero_le _) (mem_univ b)
    have a := (bound v).trans_eq vv
    have l := (bound x).trans_eq vx
    have m := (bound g).trans_eq vg
    have n := (bound j).trans_eq vj
    have pos : 1 ≤ v b := by omega
    have small : v b ≤ 2 := by nlinarith
    have y : x b ≤ 2 := by nlinarith
    have z : g b ≤ 1 := by nlinarith
    have w : j b ≤ 1 := by nlinarith
    have off := fun e f k => no ⟨b,e,f,k⟩
    generalize v b = V, x b = X, g b = G, j b = J at *
    interval_cases V <;> interval_cases X <;> interval_cases G <;> interval_cases J <;>
      first | decide | contradiction
  have lt := sum_lt_sum le ⟨u,mem_univ _,by simp [hu,xu,gu,ju]⟩
  rw [sum_add_distrib,sum_add_distrib,vx,vg,vj,vv] at lt
  contradiction

theorem off_intersection {v g : Z → ℕ} (vg : ∑ b, v b * g b = 1)
    {a : Z} (va : v a = 1) (ga : g a = 1) {b : Z} (ne : b ≠ a) : v b * g b = 0 := by
  rw [← add_sum_erase _ _ (mem_univ a),va,ga,one_mul] at vg
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp
    (add_left_cancel (vg.trans (add_zero _).symm))) b (mem_erase.mpr ⟨ne,mem_univ _⟩)

theorem pure {v x g j : Z → ℕ}
    (gg : ∑ b, g b * g b = 4) (gx : ∑ b, g b * x b = 2)
    (vg : ∑ b, v b * g b = 1) (gj : ∑ b, g b * j b = 1)
    {a : Z} (va : v a = 1) (ga : g a = 1) (ja : j a = 1) :
    ∃ b, v b = 0 ∧ x b = 0 ∧ g b = 1 ∧ j b = 0 := by
  rw [← add_sum_erase _ _ (mem_univ a),ga,one_mul] at gg gx
  by_contra no
  have small : ∑ b ∈ univ.erase a, g b * g b ≤ ∑ b ∈ univ.erase a, g b * x b := by
    apply sum_le_sum
    intro b hb
    have le := single_le_sum (f := fun b => g b * g b) (fun _ _ => Nat.zero_le _) hb
    have s : g b ≤ 1 := by nlinarith
    by_cases z : g b = 0
    · simp [z]
    have e : g b = 1 := by omega
    have d := off_intersection vg va ga (mem_erase.mp hb).1
    have f := off_intersection gj ga ja (mem_erase.mp hb).1
    rw [e,mul_one] at d
    rw [e,one_mul] at f
    have n : x b ≠ 0 := fun u => no ⟨b,d,u,e,f⟩
    rw [e,one_mul,one_mul]
    omega
  omega

end Gram
end CatLib.RankFour.RepA4
