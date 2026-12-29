/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:13:04 +08:00
-/
module

public import CatLib.Classification.RankFive.Subcategory
public import CatLib.FusionRing.Table.SubfieldRank
public import CatLib.Models.RankTwo.Tables
import Mathlib.Tactic

/-!
# Excluding the two field subrings in rank five

The Fibonacci and even level-five rules have regular operators satisfying
irreducible polynomials modulo two, of degrees two and three. Thus neither
can act on a rank-five table. This implements the subfield step of Lemma
2.3 of [Grothendieck rings of complex fusion categories, rank 5](https://hexagonmath.org/pdf/2611.00986v3).
-/

@[expose] public section
namespace CatLib.RankFive
open Polynomial FusionTable
variable {n : ℕ} [NeZero n] {t : FusionTable n} {d : Fin n → Fin n} (h : t.Laws 0 d)

include h

theorem even_of_fibonacci (s : t.Contains (RankTwo.table 1)) : 2 ∣ n := by
  let p : (ZMod 2)[X] := X ^ 2 - (1 + X)
  have degree : p.natDegree = 2 := by unfold p; compute_degree!
  have ip : Irreducible p := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [degree]; decide) ?_
    simp only [p,IsRoot,eval_sub,eval_add,eval_pow,eval_one,eval_X]
    decide
  obtain ⟨A,u,mul⟩ := s.matrices h (ZMod 2)
  rw [← degree]
  refine natDegree_dvd_rank (A 1) ip ?_
  have e := mul 1 1
  simp [RankTwo.table,Fin.sum_univ_two,u] at e
  simp only [p,map_sub,map_add,map_pow,map_one,aeval_X]
  rw [pow_two,e,sub_self]

theorem three_dvd_of_evenSU2Five (s : t.Contains (RankThree.table .evenSU2Five)) : 3 ∣ n := by
  let p : (ZMod 2)[X] := X ^ 3 - ((X ^ 2 + X + X) - 1)
  have degree : p.natDegree = 3 := by unfold p; compute_degree!
  have ip : Irreducible p := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [degree]; decide) ?_
    simp only [p,IsRoot,eval_sub,eval_add,eval_pow,eval_one,eval_X]
    decide
  obtain ⟨A,u,mul⟩ := s.matrices h (ZMod 2)
  rw [← degree]
  refine natDegree_dvd_rank (A 2) ip ?_
  have e := mul 2 2
  have f := mul 1 2
  simp [RankThree.table,RankThree.selfDualTable,Fin.sum_univ_three,u] at e f
  simp only [p,map_sub,map_add,map_pow,map_one,aeval_X]
  rw [pow_succ (A 2) 2,pow_two,e,add_mul,one_mul,f]
  abel

end CatLib.RankFive
