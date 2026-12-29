/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:20:07 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Solution

/-! # Rigidity of the normalized level-six symbols

Moving the invertible through the pentagon reduces the comparison to
the generator cube and the scalar blocks with one invertible input.
This also compares the two vacuum channels independently of labeling.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix

theorem Admissible.other_vacuum {F : Symbol} (h : Admissible F) (p : Pivots F) :
    F 3 3 3 3 0 0 = F 2 2 2 2 0 0 := by
  have s := scalarBlocks h p
  have a := (h.solution p).a
  have b : F 3 2 2 3 1 0 = F 2 2 2 2 0 0 := by
    simpa [h.right 1 2 3,p.p122130,h.mid 1 2 3] using h.path 1 2 2 2 3 3 1 0 2 0
  have c : F 2 3 2 3 1 1 = F 2 2 2 2 0 0 := by
    simpa [b,h.right 2 1 3,p.p212133,p.p122130] using (h.path 2 1 2 2 3 3 1 0 1 3).symm
  have d : F 2 3 3 2 1 0 = F 2 2 2 2 0 0 := by
    simpa [p.p121233,c,s.c211230,s.c321013] using h.path 2 3 2 1 2 1 3 3 0 1
  simpa [h.right 1 2 3,p.p123031,s.c113302,a,d] using h.path 1 2 3 3 3 3 0 0 2 1

private abbrev Index := Label × Label × Label × Label × Label × Label

private def entries : List Index :=
  [(1,1,1,1,0,0),(1,1,2,2,0,3),(1,1,3,3,0,2),(1,2,1,2,3,3),(1,2,2,1,3,0),
    (1,2,2,2,3,3),(1,2,2,3,3,2),(1,2,3,0,3,1),(1,2,3,2,3,3),(1,2,3,3,3,2),
    (1,3,1,3,2,2),(1,3,2,0,2,1),(1,3,2,2,2,3),(1,3,2,3,2,2),(1,3,3,1,2,0),
    (1,3,3,2,2,3),(1,3,3,3,2,2),(2,1,1,2,3,0),(2,1,2,1,3,3),(2,1,2,2,3,3),
    (2,1,2,3,3,3),(2,1,3,0,3,2),(2,1,3,2,3,2),(2,1,3,3,3,2),(2,2,1,1,0,3),
    (2,2,1,3,2,3),(2,2,1,2,3,3),(2,2,2,2,0,0),(2,2,2,2,0,2),(2,2,2,2,0,3),
    (2,2,2,0,2,2),(2,2,2,2,2,0),(2,2,2,2,2,2),(2,2,2,2,2,3),(2,2,2,3,2,2),
    (2,2,2,3,2,3),(2,2,2,1,3,3),(2,2,2,2,3,0),(2,2,2,2,3,2),(2,2,2,2,3,3),
    (2,2,2,3,3,2),(2,2,2,3,3,3),(2,3,1,0,1,2),(2,3,1,3,2,2),(2,3,1,2,3,2),
    (3,1,1,3,2,0),(3,1,2,0,2,3),(3,1,2,2,2,3),(3,1,2,3,2,3),(3,1,3,1,2,2),
    (3,1,3,2,2,2),(3,1,3,3,2,2),(3,2,1,0,1,3),(3,2,1,3,2,3),(3,2,1,2,3,3),
    (3,3,1,1,0,2),(3,3,1,3,2,2),(3,3,1,2,3,2)]

private def coeff (F : Symbol) (u : Index) : ℂ :=
  F u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2

set_option maxHeartbeats 1800000 in
private theorem covers : ∀ a b c d x y,
    ¬(a = 0 ∨ b = 0 ∨ c = 0) →
    (a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2)) →
    (allows a b x ∧ allows x c d ∧ allows b c y ∧ allows a y d) →
    (a,b,c,d,x,y) ∈ entries := by decide +kernel

set_option maxHeartbeats 1200000 in
/-- In the fixed gauge the vacuum coefficient determines every entry. -/
theorem Admissible.unique {F G : Symbol} (h : Admissible F) (p : Pivots F)
    (k : Admissible G) (qp : Pivots G) (e : F 2 2 2 2 0 0 = G 2 2 2 2 0 0) : F = G := by
  have s := scalarBlocks h p
  have qs := scalarBlocks k qp
  have m := h.solution p
  have qm := k.solution qp
  have same : ∀ u ∈ entries, coeff F u = coeff G u := by
    simp only [entries,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,coeff,s.c111100,p.p112203,s.c113302,p.p121233,p.p122130,p.p122233,p.p122332,p.p123031,
    p.p123233,p.p123332,s.c131322,s.c132021,s.c132223,s.c132322,s.c133120,s.c133223,
    s.c133322,s.c211230,p.p212133,p.p212233,p.p212333,s.c213032,s.c213232,m.a,
    s.c221103,p.p221323,s.c221233,p.p222202,p.p222203,m.t,m.l,m.u,
    m.v,m.d,m.e,m.r,m.m,m.w,m.j,m.h,
    m.z,s.c231012,m.b,s.c231232,s.c311320,s.c312023,s.c312223,s.c312323,
    s.c313122,s.c313222,s.c313322,s.c321013,s.c321323,s.c321233,s.c331102,s.c331322,
    s.c331232,qs.c111100,qp.p112203,qs.c113302,qp.p121233,qp.p122130,qp.p122233,qp.p122332,
    qp.p123031,qp.p123233,qp.p123332,qs.c131322,qs.c132021,qs.c132223,qs.c132322,qs.c133120,
    qs.c133223,qs.c133322,qs.c211230,qp.p212133,qp.p212233,qp.p212333,qs.c213032,qs.c213232,
    qm.a,qs.c221103,qp.p221323,qs.c221233,qp.p222202,qp.p222203,qm.t,qm.l,
    qm.u,qm.v,qm.d,qm.e,qm.r,qm.m,qm.w,qm.j,
    qm.h,qm.z,qs.c231012,qm.b,qs.c231232,qs.c311320,qs.c312023,qs.c312223,
    qs.c312323,qs.c313122,qs.c313222,qs.c313322,qs.c321013,qs.c321323,qs.c321233,qs.c331102,
    qs.c331322,qs.c331232,e]
  apply h.ext k
  intro a b c d x y gen
  by_cases u : a = 0 ∨ b = 0 ∨ c = 0
  · exact h.unit_eq k _ _ _ _ _ _ u
  by_cases ok : allows a b x ∧ allows x c d ∧ allows b c y ∧ allows a y d
  · exact same _ (covers _ _ _ _ _ _ u gen ok)
  exact (h.support.eq_zero ok).trans (k.support.eq_zero ok).symm

end CatLib.RankFour.AdjointSix
