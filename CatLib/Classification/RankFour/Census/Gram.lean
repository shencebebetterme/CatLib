/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Signs

/-! # Explicit symmetric Gram entries for the rank-four Casimir

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §§5–6 (v2).
-/

@[expose] public section
namespace CatLib.RankFour.Census

def gramEntries (p : Parameters) : Matrix (Fin 4) (Fin 4) ℤ :=
  let b00 := 4
  let b01 := p.a + p.d + p.f
  let b02 := p.b + p.g + p.i
  let b03 := p.c + p.h + p.j
  let b11 := 2 + p.a^2 + 2*p.b^2 + 2*p.c^2 + p.d^2 + 2*p.e^2 + p.f^2
  let b12 := p.a*p.b + 2*p.b*p.d + 2*p.c*p.e + p.d*p.g + 2*p.e*p.h + p.f*p.i
  let b13 := p.a*p.c + 2*p.b*p.e + 2*p.c*p.f + p.d*p.h + 2*p.e*p.i + p.f*p.j
  let b22 := 2 + p.b^2 + 2*p.d^2 + 2*p.e^2 + p.g^2 + 2*p.h^2 + p.i^2
  let b23 := p.b*p.c + 2*p.d*p.e + 2*p.e*p.f + p.g*p.h + 2*p.h*p.i + p.i*p.j
  let b33 := 2 + p.c^2 + 2*p.e^2 + 2*p.f^2 + p.h^2 + 2*p.i^2 + p.j^2
  ![![b00,b01,b02,b03],
    ![b01,b11,b12,b13],
    ![b02,b12,b22,b23],
    ![b03,b13,b23,b33]]

theorem gramEntries_eq (p : Parameters) : gramEntries p = p.casimir := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramEntries,Parameters.casimir,Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_four,Parameters.tensor,selfDualTable,Matrix.cons_val] <;> ring

end CatLib.RankFour.Census
