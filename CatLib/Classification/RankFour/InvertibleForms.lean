/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:39:10 +08:00
-/
module

public import CatLib.Classification.RankFour.Invertible

/-! # Self-dual rank-four rules with an invertible generator

Number the unit and a chosen nontrivial invertible first. Multiplication by
the latter either fixes the two other labels or exchanges them. -/

@[expose] public section
namespace CatLib.RankFour

/-- The rule with an invertible involution interchanging the last two simples. -/
def freeInvolutionTable (a b : ℕ) : FusionTable 4 :=
  selfDualTable 0 0 0 0 1 0 a b a b

/-- The rule with an invertible involution fixing the last two simples. -/
def fixedInvolutionTable (a b c d : ℕ) : FusionTable 4 :=
  selfDualTable 0 0 0 1 0 1 a b c d

/-- The single remaining fixed-action associativity equation is
`2 + ac + bd = b² + c²`. There are no free-action equations on the
two displayed natural parameters. -/
theorem selfDual_invertible_forms (t : FusionTable 4) (laws : t.Laws 0 id)
    (inv : t.InvertibleLabel 0 id 1) :
    (∃ a b, t = freeInvolutionTable a b) ∨
      ∃ a b c d, t = fixedInvolutionTable a b c d ∧ 2+a*c+b*d=b^2+c^2 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,rfl⟩ :
      ∃ a b c d e f g h i j, t = selfDualTable a b c d e f g h i j :=
    ⟨_,_,_,_,_,_,_,_,_,_,selfDual_normal_form t laws⟩
  have A : a=0 := inv 1
  have B : b=0 := inv 2
  have C : c=0 := inv 3
  subst a b c
  have dd := laws.assoc 1 1 2 2
  have ff := laws.assoc 1 1 3 3
  have gh := laws.assoc 1 2 2 3
  have ij := laws.assoc 1 2 3 3
  have last := laws.assoc 2 2 3 3
  norm_num [selfDualTable, Fin.sum_univ_four, Matrix.cons_val] at dd ff gh ij last
  have d1 : d≤1 := by nlinarith [Nat.le_mul_self d]
  have e1 : e≤1 := by nlinarith [Nat.le_mul_self e]
  have f1 : f≤1 := by nlinarith [Nat.le_mul_self f]
  rcases (show e=0 ∨ e=1 by omega) with he | he
  · have hd : d=1 := by rw [he] at dd; interval_cases d <;> norm_num at *
    have hf : f=1 := by rw [he] at ff; interval_cases f <;> norm_num at *
    subst d e f
    exact Or.inr ⟨g,h,i,j,rfl,by nlinarith only [last]⟩
  · have hd : d=0 := by rw [he] at dd; interval_cases d <;> norm_num at *
    have hf : f=0 := by rw [he] at ff; interval_cases f <;> norm_num at *
    subst d e f
    norm_num at gh ij
    exact Or.inl ⟨g,h,by rw [show i=g by omega,show j=h by omega];rfl⟩

end CatLib.RankFour
