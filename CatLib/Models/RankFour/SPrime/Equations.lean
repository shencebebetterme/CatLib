/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:59:36 +08:00
-/
module

public import CatLib.Models.RankFour.SPrime.MatrixEntries

/-! # The remaining equations for S′

A small set of pentagons constrains the eleven coefficients left by
the single-channel reduction. The subscripts index the four tensor
factors, the output and the four edges of the two outer fusion paths.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime

/-- The coefficients are named by their positions in `coefficients`.
Here `e` will be the eighth root and `h` the remaining choice of basis. -/
structure Coefficients where
  b : ℂ
  x : ℂ
  t : ℂ
  h : ℂ
  j : ℂ
  r : ℂ
  s : ℂ
  e : ℂ
  w : ℂ
  u : ℂ
  v : ℂ

def coefficients (F : Symbol) : Coefficients :=
  ⟨F 2 2 1 0 1 3, F 2 3 2 2 0 0, F 2 3 3 3 0 3, F 2 3 3 2 2 2,
    F 2 3 3 3 2 1, F 2 3 3 3 2 3, F 3 2 2 1 2 3, F 3 3 2 1 2 3,
    F 3 3 2 3 2 2, F 3 3 3 3 2 2, F 3 3 3 3 2 3⟩

structure Equations (q : Coefficients) : Prop where
  fourth : q.b ^ 4 = 1
  vacuum : q.x ≠ 0
  p222322102 : q.b * q.x = q.t * q.e
  p222331321 : q.x = q.b^2 * q.t * q.s
  p222321330 : q.b * q.x = q.x * q.j * q.e^3
  p233332033 : q.t * q.r = q.t * q.s^2 * q.w
  p233332031 : q.t * q.j = q.b * q.x * q.s^2
  p222322122 : q.t * q.u = q.b^2 * q.t * q.e * q.w
  p223312322 : q.b^2 * q.e^2 = q.e * q.u^2 + q.b^3 * q.h * q.s * q.v
  p222322333 : q.j * q.e^3 * q.u^2 = q.h * q.w * q.v + q.b^2 * q.j * q.e^3 * q.u^3
  p222201323 : 0 = q.x^2 * q.e^2 + q.b^2 * q.t * q.j * q.e^3 * q.u + q.b^2 * q.x * q.s * q.e^3 * q.u
  p222311302 : 1 = q.b^3 * q.x^2 + q.b * q.x * q.s * q.e^2 + q.b^3 * q.t * q.j * q.e
  p232232123 : q.b * q.x * q.h * q.e^2 = q.t * q.h * q.s
  p223313322 : 0 = q.h * q.s^2 * q.w + q.b^2 * q.h * q.e * q.u
  p222221323 : 0 = q.x^2 * q.e^2 + q.t * q.j * q.e^3 * q.u^2 + q.x * q.s * q.e^3 * q.w * q.u

set_option maxHeartbeats 3000000 in
theorem equations {F : Symbol} (h : Admissible F) (p : Pivots F)
    (s : ScalarBlocks F) (m : MatrixEntries F) : Equations (coefficients F) := by
  refine ⟨s.fourth,h.vacuum,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [coefficients]
  · have eq := h.path 2 2 2 3 2 2 1 0 2 2
    simp only [m.c223210,h.right 2 2 2,s.c222122,m.c223212,p.p223220,← s.mixed] at eq
    linear_combination eq + F 3 3 2 1 2 3 * F 2 3 3 3 0 3 * s.fourth
  · have eq := h.path 2 2 2 3 3 1 3 2 1 3
    simp only [p.p123332,m.c222311,m.c222313,s.c233331,s.c223132] at eq
    linear_combination eq
  · have eq := h.path 2 2 2 3 2 1 3 3 0 2
    simp only [p.p123233,m.c223210,m.c222312,m.c223230,s.c223023,← s.mixed] at eq
    linear_combination eq + F 2 3 2 2 0 0 * F 3 3 2 1 2 3 ^ 3 * F 2 3 3 3 2 1 * s.fourth
  · have eq := h.path 2 3 3 3 3 2 0 3 3 3
    simp only [s.c233023,m.c333333] at eq
    linear_combination eq + F 3 2 2 1 2 3 ^ 2 * F 2 3 3 3 0 3 * F 3 3 2 3 2 2 * s.fourth
  · have eq := h.path 2 3 3 3 3 2 0 3 1 3
    simp only [s.c233023,m.c233301,s.c333133] at eq
    linear_combination eq + F 2 2 1 0 1 3 * F 2 3 2 2 0 0 * F 3 2 2 1 2 3 ^ 2 * s.fourth
  · have eq := h.path 2 2 2 3 2 2 1 2 2 2
    simp only [m.c223212,m.c222222,s.c222122,m.c223222,← s.mixed] at eq
    linear_combination eq - F 2 3 3 3 0 3 * F 3 3 3 3 2 2 * s.fourth + F 2 2 1 0 1 3 ^ 2 * F 3 3 2 1 2 3 * F 2 3 3 3 0 3 * F 3 3 2 3 2 2 * s.fourth
  · have eq := h.pent 2 2 3 3 1 2 3 2 2
    simp only [s.c233132,s.c222122,Fin.sum_univ_four,h.off 2 2 3 3 2 0,h.off 2 2 3 3 2 1,m.c223322,
      s.c223132,m.c223323,m.c233232,← s.mixed] at eq
    linear_combination eq + F 3 3 2 1 2 3 * F 3 3 3 3 2 2 ^ 2 * s.fourth
  · have eq := h.pent 2 2 2 3 2 2 3 3 3
    simp only [m.c223233,m.c223223,Fin.sum_univ_four,h.off 2 2 2 3 2 0,h.off 2 1 3 2 3 3,m.c222322,
      m.c223323,m.c222323,m.c233233,m.c223333] at eq
    linear_combination eq + F 2 3 3 2 2 2 * F 3 3 2 3 2 2 * F 3 3 3 3 2 3 * s.fourth
  · have eq := h.pent 2 2 2 2 0 1 3 2 3
    simp only [h.off 1 2 2 0 3 2,h.off 2 2 2 0 1 3,Fin.sum_univ_four,h.off 2 2 2 3 1 0,m.c222311,p.p212033,
      m.c222312,s.c222033,m.c222322,m.c222313,s.c232033,m.c222332,
      ← s.mixed] at eq
    linear_combination eq + F 2 2 1 0 1 3 ^ 2 * F 3 3 2 1 2 3 ^ 3 * F 2 3 3 3 0 3 * F 2 3 3 3 2 1 * F 3 3 3 3 2 2 * s.fourth
  · have eq := h.pent 2 2 2 3 1 1 3 0 2
    simp only [p.p123130,h.right 2 2 1,Fin.sum_univ_four,h.off 2 2 2 3 1 0,m.c222311,m.c223210,
      m.c222312,s.c223132,p.p223220,m.c222313,s.c233132,m.c223230,
      ← s.mixed] at eq
    linear_combination eq
  · have eq := h.path 2 3 2 2 3 2 1 2 3 2
    simp only [m.c222312,m.c232323,s.c232122,m.c222313,m.c322322,← s.mixed] at eq
    linear_combination eq + F 3 2 2 1 2 3 * F 2 3 3 3 0 3 * F 2 3 3 2 2 2 * s.fourth
  · have eq := h.pent 2 2 3 3 1 3 3 2 2
    simp only [h.off 3 3 3 1 3 2,h.off 2 2 2 1 3 2,Fin.sum_univ_four,h.off 2 2 3 3 3 0,h.off 2 2 3 3 3 1,m.c223332,
      s.c223132,m.c223333,s.c233132,m.c233232] at eq
    linear_combination eq + F 3 2 2 1 2 3 ^ 2 * F 2 3 3 2 2 2 * F 3 3 2 3 2 2 * s.fourth
  · have eq := h.pent 2 2 2 2 2 1 3 2 3
    simp only [h.off 1 2 2 2 3 2,h.off 2 2 2 2 1 3,Fin.sum_univ_four,h.off 2 2 2 3 1 0,m.c222311,p.p212233,
      m.c222312,m.c222233,m.c222322,m.c222313,m.c232233,m.c222332] at eq
    linear_combination eq + F 3 3 2 1 2 3 ^ 3 * F 2 3 3 3 0 3 * F 2 3 3 3 2 1 * F 3 3 3 3 2 2 ^ 2 * s.fourth

end CatLib.RankFour.SPrime
