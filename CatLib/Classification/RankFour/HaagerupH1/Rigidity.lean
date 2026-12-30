/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:59:22 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Signs
public import CatLib.Classification.RankFour.HaagerupH1.Transport

/-! # Rigidity of the normalized H₁ connection -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Cells
variable {p : Parameter} {M N : Cells p} {q : ℂ}

/-- Fix the sign at the trivalent vertex and give the two mixed squares
the same value. No other entries will remain free. -/
structure Normal (M : Cells p) (q : ℂ) : Prop extends Coordinates M 1 1 where
  left : M.S 2 2 3 3 = q
  right : M.S 2 3 2 3 = q

namespace Normal
variable (A : Normal M q) (B : Normal N q)
include A

theorem root_ne : q ≠ 0 := by
  intro e
  have h := A.square_right (one_pow _)
  rw [A.right,e,zero_pow (by decide : 2 ≠ 0)] at h
  exact p.square_ne h.symm

theorem s2223 : M.S 2 2 2 3 = - M.S 3 2 3 3 := by
  have h := M.square2233
  rw [A.right,A.left] at h
  apply mul_right_cancel₀ A.root_ne
  linear_combination h

theorem s2232 : M.S 2 2 3 2 = - M.S 2 3 3 3 := by
  have h := M.square2323
  rw [A.right,A.left] at h
  apply mul_left_cancel₀ A.root_ne
  linear_combination h

include B in
theorem corner : M.S 2 2 2 2 = N.S 2 2 2 2 := by
  have r := M.square2322
  have v := N.square2322
  rw [A.s2232,A.s2223,← B.s2333.trans A.s2333.symm] at r
  rw [B.s2232,B.s2223,← A.s2332.trans B.s2332.symm,← A.s3233.trans B.s3233.symm] at v
  apply mul_left_cancel₀ B.mixed_ne
  linear_combination v - r

private def squares : List (Vertex × Vertex × Vertex × Vertex) :=
  [(0,1,1,0),(0,1,1,3),(1,0,0,1),(1,0,3,1),(1,3,3,1),(1,3,3,2),
   (1,3,3,3),(2,2,2,2),(2,2,2,3),(2,2,3,2),(2,2,3,3),(2,3,2,3),
   (2,3,3,2),(2,3,3,3),(3,1,1,3),(3,1,2,3),(3,1,3,3),(3,2,2,3),
   (3,2,3,3),(3,3,3,3)]

omit A in
private theorem covers : ∀ x j v z : Vertex, Edge x j ∧ Edge x v ∧ Edge v z ∧ Edge j z →
    (x,j,v,z) ∈ squares ∨ (z,v,j,x) ∈ squares := by decide +kernel

include B in
private theorem ordered {x j v z : Vertex} (e : (x,j,v,z) ∈ squares) :
    M.S x j v z = N.S x j v z := by
  simp only [squares,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact A.root.trans B.root.symm
  · exact A.next.trans B.next.symm
  · exact A.s1001.trans B.s1001.symm
  · exact A.s1031.trans B.s1031.symm
  · exact A.s1331.trans B.s1331.symm
  · exact A.third.trans B.third.symm
  · exact A.loop.trans B.loop.symm
  · exact A.corner B
  · rw [A.s2223,B.s2223,A.s3233,B.s3233]
  · rw [A.s2232,B.s2232,A.s2333,B.s2333]
  · exact A.left.trans B.left.symm
  · exact A.right.trans B.right.symm
  · exact A.s2332.trans B.s2332.symm
  · exact A.s2333.trans B.s2333.symm
  · exact A.s3113.trans B.s3113.symm
  · exact A.s3123.trans B.s3123.symm
  · exact A.s3133.trans B.s3133.symm
  · exact A.s3223.trans B.s3223.symm
  · exact A.s3233.trans B.s3233.symm
  · exact A.center.trans B.center.symm

include B in
theorem equal : M.D = N.D := by
  funext x j v z
  unfold D
  by_cases e : Edge x j ∧ Edge x v ∧ Edge v z ∧ Edge j z
  · rcases covers x j v z e with u|u
    · rw [A.ordered B u]
    · rw [M.rotate x j v z e.1 e.2.1 e.2.2.1 e.2.2.2,
        N.rotate x j v z e.1 e.2.1 e.2.2.1 e.2.2.2,A.ordered B u]
  rw [M.zero x j v z e,N.zero x j v z e]

end Normal
end Cells

end CatLib.RankFour.HaagerupH1
