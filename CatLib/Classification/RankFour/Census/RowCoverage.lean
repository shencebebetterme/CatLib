/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:15:48 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.SmallRows

/-! # Coverage of the bounded search -/

@[expose] public section
namespace CatLib.RankFour.Census
set_option maxHeartbeats 480000

/-- Upper bounds in the first row and the total squared norm put an
associative table into one of the checked fibers. -/
theorem covered_of_bounds {a b c d e f g h i j : ℕ} (done : complete = true)
    (bc : b ≤ c) (sum : a+b+c ≤ 12) (dd : d ≤ 12) (ff : f ≤ 12)
    (bd : 2+a^2+2*b^2+2*c^2+d^2+2*e^2+f^2 ≤ 177)
    (G : g < 60) (H : h < 60) (I : i < 60) (J : j < 60)
    (eqs : (Parameters.mk a b c d e f g h i j).equations)
    (sq : admissibleSquares ⟨a,b,c,d,e,f,g,h,i,j⟩ = true) :
    covered ⟨a,b,c,d,e,f,g,h,i,j⟩ = true := by
  have s := List.all_eq_true.mp done b (List.mem_range.mpr (by omega))
  have u := List.all_eq_true.mp s c (List.mem_range.mpr (by omega))
  have le : 2*b^2+2*c^2 ≤ 175 := by omega
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr bc,not_lt.mpr le,false_or] at u
  have v := List.all_eq_true.mp u d (List.mem_range.mpr (by omega))
  have ee : e < 10 := by
    by_contra! h
    have : 10^2 ≤ e^2 := Nat.pow_le_pow_left h 2
    omega
  have w := List.all_eq_true.mp v e (List.mem_range.mpr ee)
  have le' : 2*b^2 + 2*c^2 + d^2 + 2*e^2 ≤ 175 := by omega
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr le',false_or] at w
  have x := List.all_eq_true.mp w f (List.mem_range.mpr (by omega))
  have le'' : 2*b^2 + 2*c^2 + d^2 + 2*e^2 + f^2 ≤ 175 := by omega
  simp only [firstDiagonal,not_lt.mpr le'',ite_false] at x
  have ha : a ∈ (if b=0 ∧ c=0 then [1] else List.range (13-b-c)) := by
    split
    · obtain ⟨rfl,rfl⟩ := ‹b=0 ∧ c=0›
      have z : (a:ℤ) = 1 := (of_decide_eq_true sq).1 ⟨rfl,rfl⟩
      exact List.mem_singleton.mpr (by exact_mod_cast z)
    · exact List.mem_range.mpr (by omega)
  have u := List.all_eq_true.mp x a ha
  have le''' : a^2+(2*b^2 + 2*c^2 + d^2 + 2*e^2 + f^2) ≤ 175 := by omega
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr le''',false_or] at u
  exact List.all_eq_true.mp u _ (mem_completions G H I J eqs)

end CatLib.RankFour.Census
