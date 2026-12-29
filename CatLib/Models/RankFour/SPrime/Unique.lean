/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:02:46 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.Solve

/-! # Rigidity of the normalized S′ associator

The two parameters left after the first gauge change are the phase
and a nonzero coefficient. Rescale a last time to make the latter one.
The common free-involution comparison then propagates uniqueness.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime
open FreeInvolution (Index coeff)
open FSymbol

theorem Admissible.constraints {F : Symbol} (h : Admissible F) (p : Pivots F) :
    Equations (coefficients F) :=
  let s := scalarBlocks h p
  equations h p s (matrixEntries h p s)

/-- Complete the pivot gauge by fixing the last free coefficient. -/
theorem Admissible.complete {F : Symbol} (h : Admissible F) (p : Pivots F) :
    ∃ g : Label → Label → Label → ℂˣ, UnitalGauge 0 g ∧ Pivots (gauge g F) ∧
      gauge g F 2 3 3 2 2 2 = 1 := by
  let a := FreeInvolution.entryUnit F 2 3 3 2 2 2
  let g : Label → Label → Label → ℂˣ := fun i j k => match i,j,k with
    | 1,1,0 | 1,3,2 | 3,1,2 | 3,3,2 => a
    | 2,2,1 | 2,2,3 => a⁻¹
    | _,_,_ => 1
  refine ⟨g,fun i => ?_,?_,?_⟩
  · fin_cases i <;> exact ⟨rfl,rfl⟩
  · constructor <;> simp [gauge,g,p.p112203,p.p121233,p.p122031,p.p122233,p.p122332,p.p123130,
      p.p123233,p.p123332,p.p212033,p.p212233,p.p212333,p.p221323,
      p.p223220]
  · refine FreeInvolution.gauge_pivot F g (Admissible.constraints h p).h_ne ?_
    simp [g,a]

private def entries : List Index :=
  [(1,1,1,1,0,0),(1,1,2,2,0,3),(1,1,3,3,0,2),(1,2,1,2,3,3),(1,2,2,0,3,1),
    (1,2,2,2,3,3),(1,2,2,3,3,2),(1,2,3,1,3,0),(1,2,3,2,3,3),(1,2,3,3,3,2),
    (1,3,1,3,2,2),(1,3,2,1,2,0),(1,3,2,2,2,3),(1,3,2,3,2,2),(1,3,3,0,2,1),
    (1,3,3,2,2,3),(1,3,3,3,2,2),(2,1,1,2,3,0),(2,1,2,0,3,3),(2,1,2,2,3,3),
    (2,1,2,3,3,3),(2,1,3,1,3,2),(2,1,3,2,3,2),(2,1,3,3,3,2),(2,2,1,0,1,3),
    (2,2,1,2,3,3),(2,2,1,3,2,3),(2,2,2,0,3,3),(2,2,2,1,2,2),(2,2,2,2,2,2),
    (2,2,2,2,2,3),(2,2,2,2,3,2),(2,2,2,2,3,3),(2,2,2,3,1,1),(2,2,2,3,1,2),
    (2,2,2,3,1,3),(2,2,2,3,2,1),(2,2,2,3,2,2),(2,2,2,3,2,3),(2,2,2,3,3,1),
    (2,2,2,3,3,2),(2,2,2,3,3,3),(2,3,1,1,0,2),(2,3,1,2,3,2),(2,3,1,3,2,2),
    (3,1,1,3,2,0),(3,1,2,1,2,3),(3,1,2,2,2,3),(3,1,2,3,2,3),(3,1,3,0,2,2),
    (3,1,3,2,2,2),(3,1,3,3,2,2),(3,2,1,1,0,3),(3,2,1,2,3,3),(3,2,1,3,2,3),
    (3,3,1,0,1,2),(3,3,1,2,3,2),(3,3,1,3,2,2)]

set_option maxHeartbeats 1800000 in
private theorem covers : ∀ a b c d x y,
    ¬(a = 0 ∨ b = 0 ∨ c = 0) →
    (a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2)) →
    (allows a b x ∧ allows x c d ∧ allows b c y ∧ allows a y d) →
    (a,b,c,d,x,y) ∈ entries := by decide +kernel

set_option maxHeartbeats 1600000 in
/-- The phase and last gauge coordinate determine the full associator. -/
theorem Admissible.unique {F G : Symbol} (h : Admissible F) (p : Pivots F)
    (k : Admissible G) (qp : Pivots G) (e : F 3 3 2 1 2 3 = G 3 3 2 1 2 3)
    (w : F 2 3 3 2 2 2 = G 2 3 3 2 2 2) : F = G := by
  have s := scalarBlocks h p
  have qs := scalarBlocks k qp
  have m := matrixEntries h p s
  have qm := matrixEntries k qp qs
  have d := (equations h p s m).unique (equations k qp qs qm) e w
  have db : F 2 2 1 0 1 3 = G 2 2 1 0 1 3 := congrArg Coefficients.b d
  have dx : F 2 3 2 2 0 0 = G 2 3 2 2 0 0 := congrArg Coefficients.x d
  have dt : F 2 3 3 3 0 3 = G 2 3 3 3 0 3 := congrArg Coefficients.t d
  have dj : F 2 3 3 3 2 1 = G 2 3 3 3 2 1 := congrArg Coefficients.j d
  have dr : F 2 3 3 3 2 3 = G 2 3 3 3 2 3 := congrArg Coefficients.r d
  have ds : F 3 2 2 1 2 3 = G 3 2 2 1 2 3 := congrArg Coefficients.s d
  have dw : F 3 3 2 3 2 2 = G 3 3 2 3 2 2 := congrArg Coefficients.w d
  have du : F 3 3 3 3 2 2 = G 3 3 3 3 2 2 := congrArg Coefficients.u d
  have dv : F 3 3 3 3 2 3 = G 3 3 3 3 2 3 := congrArg Coefficients.v d
  apply h.ext_entries k covers
  simp only [entries,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,coeff,
    s.c111100,p.p112203,s.c113302,p.p121233,p.p122031,p.p122233,p.p122332,p.p123130,
    p.p123233,p.p123332,s.c131322,s.c132120,s.c132223,s.c132322,s.c133021,s.c133223,
    s.c133322,s.c211230,p.p212033,p.p212233,p.p212333,s.c213232,s.c213332,s.c221233,
    p.p221323,s.c222033,s.c222122,m.c222222,m.c222223,m.c222232,m.c222233,m.c222311,
    m.c222312,m.c222313,m.c222321,m.c222322,m.c222323,m.c222331,m.c222332,m.c222333,
    s.c231102,s.c231232,s.c231322,s.c311320,s.c312123,s.c312223,s.c312323,s.c313022,
    s.c313222,s.c313322,s.c321103,s.c321233,s.c321323,s.c331012,s.c331232,s.c331322,
    qs.c111100,qp.p112203,qs.c113302,qp.p121233,qp.p122031,qp.p122233,qp.p122332,qp.p123130,
    qp.p123233,qp.p123332,qs.c131322,qs.c132120,qs.c132223,qs.c132322,qs.c133021,qs.c133223,
    qs.c133322,qs.c211230,qp.p212033,qp.p212233,qp.p212333,qs.c213232,qs.c213332,qs.c221233,
    qp.p221323,qs.c222033,qs.c222122,qm.c222222,qm.c222223,qm.c222232,qm.c222233,qm.c222311,
    qm.c222312,qm.c222313,qm.c222321,qm.c222322,qm.c222323,qm.c222331,qm.c222332,qm.c222333,
    qs.c231102,qs.c231232,qs.c231322,qs.c311320,qs.c312123,qs.c312223,qs.c312323,qs.c313022,
    qs.c313222,qs.c313322,qs.c321103,qs.c321233,qs.c321323,qs.c331012,qs.c331232,qs.c331322,
    ← s.mixed,← qs.mixed,db,dx,dt,w,dj,dr,ds,e,dw,du,dv]

end CatLib.RankFour.SPrime
